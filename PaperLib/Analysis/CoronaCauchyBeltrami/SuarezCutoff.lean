module
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezDyadic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.Wirtinger.Radial
/-!
# Smooth Polar Dyadic Partition of Unity, Zero-Disc Cutoffs, and Boundary-Ball Covering
Under standard Lean axioms, smooth cutoffs and Carleson-box covering geometry on $B(0, 1) \subset
\mathbb{C}$ for
Suárez's $\bar\partial$-perturbation step.
-/
@[expose] public section
open Set Metric Filter MeasureTheory
open Real (smoothTransition)
open TauCeti (conjWirtingerDeriv pseudoHyperbolicExpr)
open scoped Real ComplexConjugate Topology ContDiff
namespace Complex
/-- Symmetry identity `Real.smoothTransition x + Real.smoothTransition (1 - x) = 1`. -/
theorem smoothTransition_add_one_sub (x : ℝ) :
    smoothTransition x + smoothTransition (1 - x) = 1 := by
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
    div_self (Real.smoothTransition.pos_denom x).ne']
/-- Explicit positive uniform upper bound on `|deriv Real.smoothTransition x|`. -/
noncomputable def smoothTransitionDerivBound : ℝ :=
  sSup (Set.range (fun x : ℝ ↦ |deriv smoothTransition x|)) + 1
/-- Definitional unfolding of `Complex.smoothTransitionDerivBound`. -/
theorem smoothTransitionDerivBound_def : smoothTransitionDerivBound =
    sSup (Set.range (fun x : ℝ ↦ |deriv smoothTransition x|)) + 1 := rfl
private lemma bddAbove_range_abs_deriv_st :
    BddAbove (Set.range (fun x : ℝ ↦ |deriv smoothTransition x|)) := by
  have hc : Continuous (fun x : ℝ ↦ |deriv smoothTransition x|) :=
    ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)).abs
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only; by_cases h0 : x < 0
  · rw [Filter.EventuallyEq.deriv_eq ((gt_mem_nhds h0).mono fun _ hy ↦
        Real.smoothTransition.zero_of_nonpos hy.le), deriv_const, abs_zero]
    exact le_max_right _ _
  · by_cases h1 : 1 < x
    · rw [Filter.EventuallyEq.deriv_eq ((lt_mem_nhds h1).mono fun _ hy ↦
          Real.smoothTransition.one_of_one_le hy.le), deriv_const, abs_zero]
      exact le_max_right _ _
    · have hb := hM x ⟨not_lt.mp h0, not_lt.mp h1⟩
      rw [Real.norm_eq_abs, abs_abs] at hb; exact hb.trans (le_max_left _ _)
/-- Positivity of `Complex.smoothTransitionDerivBound`. -/
theorem smoothTransitionDerivBound_pos : 0 < smoothTransitionDerivBound := by
  rw [smoothTransitionDerivBound_def]
  linarith [(abs_nonneg _).trans (le_csSup bddAbove_range_abs_deriv_st ⟨0, rfl⟩)]
/-- Uniform derivative bound `|deriv Real.smoothTransition x| ≤ smoothTransitionDerivBound`. -/
theorem abs_deriv_smoothTransition_le (x : ℝ) :
    |deriv smoothTransition x| ≤ smoothTransitionDerivBound := by
  rw [smoothTransitionDerivBound_def]; linarith [le_csSup bddAbove_range_abs_deriv_st ⟨x, rfl⟩]
private noncomputable abbrev stB : ℝ := smoothTransitionDerivBound
private lemma st0 {x : ℝ} (h : x ≤ 0) : smoothTransition x = 0 :=
  Real.smoothTransition.zero_of_nonpos h
private lemma st1 {x : ℝ} (h : 1 ≤ x) : smoothTransition x = 1 :=
  Real.smoothTransition.one_of_one_le h
private lemma st_nn (x : ℝ) : 0 ≤ smoothTransition x := Real.smoothTransition.nonneg x
private lemma st_le1 (x : ℝ) : smoothTransition x ≤ 1 := Real.smoothTransition.le_one x
private lemma hp_pos (n : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
private lemma hp_succ_le (m : ℕ) : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ m + 1)).trans_eq (pow_one _)
private lemma hp_mul_two (n : ℕ) : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
private noncomputable abbrev cw (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  conjWirtingerDeriv (fun w ↦ (f w : ℂ)) z 1
private noncomputable abbrev rotC (m k : ℕ) : ℂ :=
  exp (-(((-π + 2 * π * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * I))
private lemma cw_eq_zero_of_ev_const {f : ℂ → ℝ} {z : ℂ} {c : ℝ} (hev : f =ᶠ[𝓝 z] fun _ ↦ c) :
    cw f z = 0 := by
  have hev' : (fun w ↦ (f w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (c : ℂ) := hev.mono fun _ hw ↦ by simp [hw]
  rw [cw, hev'.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply, fderiv_const_apply]
  simp only [zero_apply, smul_zero, add_zero]
private lemma norm_fderiv_st_affine_le {φ : ℂ → ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (a b d : ℝ) : ‖fderiv ℝ (fun w ↦ smoothTransition ((a * φ w + b) / d)) z‖ ≤
      stB * |a / d| * ‖fderiv ℝ φ z‖ := by
  have haff : HasFDerivAt (fun w ↦ (a * φ w + b) / d) ((a / d) • fderiv ℝ φ z) z := by
    have h2 : HasFDerivAt (fun w ↦ (a * φ w + b) / d) (d⁻¹ • (a • fderiv ℝ φ z)) z :=
      (((hφ.hasFDerivAt.const_mul a).add_const b).const_mul d⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by ring)
    convert h2 using 1; ext v; simp only [smul_apply, smul_eq_mul, div_eq_mul_inv]; ring
  have hcomp := (((Real.smoothTransition.contDiff (n := 2)).differentiable
    (by simp) _).hasDerivAt).comp_hasFDerivAt z haff
  change ‖fderiv ℝ (smoothTransition ∘ fun w ↦ (a * φ w + b) / d) z‖ ≤ _
  rw [hcomp.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_le _) (abs_nonneg _)) (norm_nonneg _)
private lemma setIntegral_cw_le_of_closedBall {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) {c : ℂ} (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖cw f z‖ ≤ M)
    (hsupp : ∀ z ∈ ball (0 : ℂ) 1, z ∉ closedBall c R → cw f z = 0) :
    ∫ z in ball (0 : ℂ) 1, ‖cw f z‖ ≤ M * (R ^ 2 * π) := by
  let g : ℂ → ℝ := fun z ↦ ‖cw f z‖
  have hgc : Continuous g := (contDiff_iff_contDiffAt.mpr fun z ↦
    (ofRealCLM.contDiff.comp hf).contDiffAt.conjWirtingerDeriv_apply (m := 1)
      (by norm_num) 1).continuous.norm
  have hS : MeasurableSet (ball (0 : ℂ) 1 ∩ closedBall c R) :=
    isOpen_ball.measurableSet.inter isClosed_closedBall.measurableSet
  have hfin : volume (ball (0 : ℂ) 1 ∩ closedBall c R) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (by simp [Complex.volume_ball])
  have hint : IntegrableOn g (ball (0 : ℂ) 1 ∩ closedBall c R) volume :=
    IntegrableOn.of_bound hfin hgc.aestronglyMeasurable M (ae_restrict_of_forall_mem hS fun z hz ↦
      by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hbd z hz.1)
  rw [show ∫ z in ball (0 : ℂ) 1, g z = ∫ z in ball (0 : ℂ) 1 ∩ closedBall c R, g z by
    rw [← setIntegral_indicator isClosed_closedBall.measurableSet]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    by_cases hzc : z ∈ closedBall c R
    · simp [Set.indicator_of_mem hzc]
    · simp [Set.indicator_of_notMem hzc, g, hsupp z hz hzc]]
  have hcb : volume (closedBall c R) = ENNReal.ofReal (R ^ 2 * π) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg R)]
  have hvol : volume.real (ball (0 : ℂ) 1 ∩ closedBall c R) ≤ R ^ 2 * π :=
    (ENNReal.toReal_mono (by rw [hcb]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)).trans_eq
      (by rw [hcb, ENNReal.toReal_ofReal (by positivity)])
  have hmono := setIntegral_mono_on hint (integrableOn_const hfin.ne) hS fun z hz ↦ hbd z hz.1
  rw [setIntegral_const, smul_eq_mul] at hmono
  exact hmono.trans (by rw [mul_comm M]; exact mul_le_mul_of_nonneg_right hvol hM)
/-- Smooth radial transition across the $n$-th dyadic seam $r_n = 1 - 2^{-n}$. -/
noncomputable def radialStep (n : ℕ) (r : ℝ) : ℝ :=
  smoothTransition ((r - (1 - (1 / 2 : ℝ) ^ n - (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n)) /
    (2 * (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n))
/-- Definitional unfolding of `Complex.radialStep`. -/
theorem radialStep_def (n : ℕ) (r : ℝ) :
    radialStep n r = smoothTransition ((r - (1 - (1 / 2 : ℝ) ^ n -
      (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n)) / (2 * (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n)) := rfl
/-- Smooth radial dyadic bump for generation $n$. -/
noncomputable def radialBump (n : ℕ) (r : ℝ) : ℝ :=
  if n = 0 then 1 - radialStep 1 r else radialStep n r - radialStep (n + 1) r
/-- Definitional unfolding of `Complex.radialBump`. -/
theorem radialBump_def (n : ℕ) (r : ℝ) : radialBump n r =
    if n = 0 then 1 - radialStep 1 r else radialStep n r - radialStep (n + 1) r := rfl
private lemma radialStep_eq_zero_of_le (n : ℕ) {r : ℝ}
    (hr : r ≤ 1 - (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ n) : radialStep n r = 0 :=
  st0 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
private lemma radialStep_eq_one_of_ge (n : ℕ) {r : ℝ}
    (hr : 1 - (15 / 16 : ℝ) * (1 / 2 : ℝ) ^ n ≤ r) : radialStep n r = 1 :=
  st1 ((one_le_div (by positivity)).mpr (by linarith))
private lemma contDiff_radialStep (n : ℕ) : ContDiff ℝ ∞ (radialStep n) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_id.sub contDiff_const).div_const _)
/-- Smoothness (`C^∞`) of `Complex.radialBump n` on `ℝ`. -/
theorem contDiff_radialBump (n : ℕ) : ContDiff ℝ ∞ (radialBump n) := by
  rcases n with _ | m
  · rw [show radialBump 0 = fun r ↦ 1 - radialStep 1 r by ext r; simp [radialBump_def]]
    exact contDiff_const.sub (contDiff_radialStep 1)
  · rw [show radialBump (m + 1) = fun r ↦ radialStep (m + 1) r - radialStep (m + 2) r by
      ext r; simp [radialBump_def]]
    exact (contDiff_radialStep (m + 1)).sub (contDiff_radialStep (m + 2))
private lemma rs_nn (n : ℕ) (r : ℝ) : 0 ≤ radialStep n r := st_nn _
private lemma rs_le1 (n : ℕ) (r : ℝ) : radialStep n r ≤ 1 := st_le1 _
/-- Nonnegativity of `Complex.radialBump`. -/
theorem radialBump_nonneg (n : ℕ) (r : ℝ) : 0 ≤ radialBump n r := by
  rw [radialBump_def]; split_ifs
  · linarith [rs_le1 1 r]
  · by_cases hr : r ≤ 1 - (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
    · rw [radialStep_eq_zero_of_le (n + 1) hr, sub_zero]; exact rs_nn n r
    · push Not at hr; rw [pow_succ] at hr
      rw [radialStep_eq_one_of_ge n (by linarith [hp_pos n])]; linarith [rs_le1 (n + 1) r]
/-- Upper bound `radialBump n r ≤ 1`. -/
theorem radialBump_le_one (n : ℕ) (r : ℝ) : radialBump n r ≤ 1 := by
  rw [radialBump_def]; split_ifs
  · linarith [rs_nn 1 r]
  · linarith [rs_le1 n r, rs_nn (n + 1) r]
/-- For `n ≥ 1`, `radialBump n r = 0` whenever `r ≤ 1 - (17/16) * 2^{-n}`. -/
theorem radialBump_eq_zero_of_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ≤ 1 - (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ n) : radialBump n r = 0 := by
  rw [radialBump_def]; simp only [show n ≠ 0 by omega, ↓reduceIte]
  rw [radialStep_eq_zero_of_le n hr, radialStep_eq_zero_of_le (n + 1)
    (by rw [pow_succ]; linarith [hp_pos n]), sub_self]
/-- For `r ≤ 15/32`, `radialBump 0 r = 1`. -/
theorem radialBump_zero_eq_one_of_le {r : ℝ} (hr : r ≤ 15 / 32) : radialBump 0 r = 1 := by
  rw [radialBump_def]; simp only [↓reduceIte]
  rw [radialStep_eq_zero_of_le 1 (by norm_num; linarith), sub_zero]
/-- For every `n`, `radialBump n r = 0` whenever `r ≥ 1 - (15/16) * 2^{-(n+1)}`. -/
theorem radialBump_eq_zero_of_ge (n : ℕ) {r : ℝ}
    (hr : 1 - (15 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ r) : radialBump n r = 0 := by
  rw [radialBump_def]; split_ifs with h0
  · subst h0; rw [radialStep_eq_one_of_ge 1 hr, sub_self]
  · rw [radialStep_eq_one_of_ge n (by rw [pow_succ] at hr; linarith [hp_pos n]),
      radialStep_eq_one_of_ge (n + 1) hr, sub_self]
/-- Telescoping partial sum of `Complex.radialBump`. -/
theorem sum_radialBump_range (N : ℕ) (r : ℝ) :
    ∑ n ∈ Finset.range (N + 1), radialBump n r = 1 - radialStep (N + 1) r := by
  induction N with
  | zero => simp [radialBump_def]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, radialBump_def]; simp only [Nat.succ_ne_zero, ↓reduceIte]; ring
/-- On `r ≤ 1 - (17/16) * 2^{-(N+1)}`, the radial bumps `0, …, N` sum to `1`. -/
theorem sum_radialBump_range_eq_one (N : ℕ) {r : ℝ}
    (hr : r ≤ 1 - (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ (N + 1)) :
    ∑ n ∈ Finset.range (N + 1), radialBump n r = 1 := by
  rw [sum_radialBump_range, radialStep_eq_zero_of_le (N + 1) hr, sub_zero]
private lemma radialBump_norm_ev_const (n : ℕ) :
    (fun z : ℂ ↦ radialBump n ‖z‖) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ if n = 0 then (1 : ℝ) else 0 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 15 / 32))] with w hw
  rcases n with _ | m
  · exact radialBump_zero_eq_one_of_le (mem_ball_zero_iff.mp hw).le
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact radialBump_eq_zero_of_le (by omega)
      (by linarith [hp_succ_le m, (mem_ball_zero_iff.mp hw).le])
/-- `z ↦ radialBump n ‖z‖` is `C^∞` on all of `ℂ`, including at `z = 0`. -/
theorem contDiff_radialBump_norm (n : ℕ) : ContDiff ℝ ∞ (fun z : ℂ ↦ radialBump n ‖z‖) := by
  rw [contDiff_iff_contDiffAt]; intro z; by_cases hz : z = 0
  · subst hz; exact contDiffAt_const.congr_of_eventuallyEq (radialBump_norm_ev_const n)
  · exact (contDiff_radialBump n).contDiffAt.comp z (contDiffAt_norm ℝ hz)
private lemma norm_fderiv_radialBump_norm_le (n : ℕ) (z : ℂ) :
    ‖fderiv ℝ (fun w : ℂ ↦ radialBump n ‖w‖) z‖ ≤ 24 * stB * (2 : ℝ) ^ n := by
  have hM := smoothTransitionDerivBound_pos; by_cases hz : z = 0
  · subst hz; rw [(radialBump_norm_ev_const n).fderiv_eq, fderiv_const_apply, norm_zero]; positivity
  · have hstep : ∀ k, ‖fderiv ℝ (fun w : ℂ ↦ radialStep k ‖w‖) z‖ ≤
        8 * stB * (2 : ℝ) ^ k := fun k ↦ by
      set d : ℝ := 2 * (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k
      have hd : 0 < d := by dsimp only [d]; positivity
      have h1 := norm_fderiv_st_affine_le
        ((contDiffAt_norm (n := 1) ℝ hz).differentiableAt one_ne_zero) 1
        (-(1 - (1 / 2 : ℝ) ^ k - (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k)) d
      rw [show (fun w : ℂ ↦ smoothTransition ((1 * ‖w‖ +
          -(1 - (1 / 2 : ℝ) ^ k - (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k)) / d)) =
          fun w : ℂ ↦ radialStep k ‖w‖ by ext w; simp [radialStep_def, d, sub_eq_add_neg],
        abs_of_pos (div_pos one_pos hd), show 1 / d = 8 * (2 : ℝ) ^ k by
          dsimp only [d]; field_simp [hd.ne']; linarith [hp_mul_two k]] at h1
      have hnl : ‖fderiv ℝ (fun w : ℂ ↦ ‖w‖) z‖ ≤ 1 :=
        NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm
      linarith [h1.trans (mul_le_mul_of_nonneg_left hnl (by positivity))]
    rcases n with _ | m
    · rw [show (fun w : ℂ ↦ radialBump 0 ‖w‖) = fun w ↦ 1 - radialStep 1 ‖w‖ by
        ext w; simp [radialBump_def], fderiv_const_sub, norm_neg]
      have h1 := hstep 1; simp only [pow_one, pow_zero, mul_one] at h1 ⊢; linarith
    · have hd : ∀ k, DifferentiableAt ℝ (fun w : ℂ ↦ radialStep k ‖w‖) z := fun k ↦
        ((contDiff_radialStep k).differentiable (by simp) _).comp z
          ((contDiffAt_norm (n := 1) ℝ hz).differentiableAt one_ne_zero)
      rw [show (fun w : ℂ ↦ radialBump (m + 1) ‖w‖) =
        fun w ↦ radialStep (m + 1) ‖w‖ - radialStep (m + 2) ‖w‖ by ext w; simp [radialBump_def],
        fderiv_fun_sub (hd (m + 1)) (hd (m + 2))]
      have h1 := hstep (m + 1); have h2 := hstep (m + 2); rw [pow_succ (2 : ℝ) (m + 1)] at h2
      linarith [norm_sub_le (fderiv ℝ (fun w : ℂ ↦ radialStep (m + 1) ‖w‖) z)
        (fderiv ℝ (fun w : ℂ ↦ radialStep (m + 2) ‖w‖) z)]
private noncomputable def circleDist (x y : ℝ) : ℝ := min |x - y| (1 - |x - y|)
private lemma circleDist_comm (x y : ℝ) : circleDist x y = circleDist y x := by
  simp only [circleDist, abs_sub_comm]
private lemma circleDist_nonneg {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ circleDist x y := le_min (abs_nonneg _)
  (by linarith [(abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩ : |x - y| ≤ 1)])
private lemma circleDist_le_half (x y : ℝ) : circleDist x y ≤ 1 / 2 :=
  (le_total |x - y| (1 / 2)).elim (min_le_left _ _).trans fun h ↦
    (min_le_right _ _).trans (by linarith)
private lemma circleDist_triangle {x y z : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) (hz : z ∈ Ico (0 : ℝ) 1) :
    circleDist x z ≤ circleDist x y + circleDist y z := by
  have hsum : |x - y| + |y - z| + |x - z| ≤ 2 := by
    rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
      rcases le_total x z with h3 | h3 <;>
      simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *] <;>
      linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
  have ha := abs_sub_le x y z; have hb := abs_sub_le y x z; rw [abs_sub_comm y x] at hb
  have hc := abs_sub_le x z y; rw [abs_sub_comm z y] at hc; unfold circleDist
  rcases le_total |x - y| (1 - |x - y|) with h1 | h1 <;>
    rcases le_total |y - z| (1 - |y - z|) with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, *]
  · exact (min_le_left _ _).trans ha
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)
private lemma center_mem_Ico {n k : ℕ} (hk : k < 2 ^ n) :
    ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n ∈ Ico (0 : ℝ) 1 := by
  have hk_r : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
  exact ⟨by positivity, by nlinarith [hp_mul_two n, hp_pos n]⟩
private lemma circleDist_angIdx_le (n : ℕ) (z : ℂ) :
    circleDist (dyadicAngle z) (((dyadicAngIdx n z : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n) ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
  have h := dyadicAngIdx_bounds n z
  (min_le_left _ _).trans (abs_le.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩)
private lemma ang_adj_of_circleDist_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hd : circleDist (((a : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n)
        (((b : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n) < 2 * (1 / 2 : ℝ) ^ n) :
    a = b ∨ (a + 1) % 2 ^ n = b ∨ (b + 1) % 2 ^ n = a := by
  have hp := hp_pos n; have hpow := hp_mul_two n; unfold circleDist at hd
  rw [show ((a : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n - ((b : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n =
      (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (1 / 2 : ℝ) ^ n by push_cast; ring,
    abs_mul, abs_of_pos hp, ← Int.cast_abs] at hd
  rcases min_lt_iff.mp hd with h1 | h2
  · have hz : |(a : ℤ) - b| < 2 := by
      have : ((|(a : ℤ) - b| : ℤ) : ℝ) < 2 := by nlinarith
      exact_mod_cast this
    rw [abs_lt] at hz
    rcases show a = b ∨ a + 1 = b ∨ b + 1 = a by omega with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by rw [h, Nat.mod_eq_of_lt hb]))
    · exact Or.inr (Or.inr (by rw [h, Nat.mod_eq_of_lt ha]))
  · have hz : ((2 ^ n : ℕ) : ℤ) - 2 < |(a : ℤ) - b| := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_sub, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
        Int.cast_ofNat]; nlinarith
    rcases lt_abs.mp hz with hlt | hlt
    · have : a + 1 = 2 ^ n ∧ b = 0 := by omega
      exact Or.inr (Or.inl (by rw [this.1, Nat.mod_self, this.2]))
    · have : b + 1 = 2 ^ n ∧ a = 0 := by omega
      exact Or.inr (Or.inr (by rw [this.1, Nat.mod_self, this.2]))
private lemma norm_exp_two_pi_sub_eq (x y : ℝ) :
    ‖exp (((2 * π * x - π : ℝ) : ℂ) * I) - exp (((2 * π * y - π : ℝ) : ℂ) * I)‖ =
      2 * |Real.sin (π * circleDist x y)| := by
  have h1 : exp (((2 * π * x - π : ℝ) : ℂ) * I) - exp (((2 * π * y - π : ℝ) : ℂ) * I) =
      exp (((π * (x + y) - π : ℝ) : ℂ) * I) * (((2 * Real.sin (π * (x - y)) : ℝ) : ℂ) * I) := by
    rw [show (((2 * Real.sin (π * (x - y)) : ℝ) : ℂ) * I) =
        exp (((π * (x - y) : ℝ) : ℂ) * I) - exp (((-(π * (x - y)) : ℝ) : ℂ) * I) by
      rw [exp_mul_I, exp_mul_I]; simp only [ofReal_neg, cos_neg, sin_neg]; push_cast; ring,
      mul_sub, ← exp_add, ← exp_add]; congr 2 <;> push_cast <;> ring
  rw [h1, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1
  rw [show |Real.sin (π * (x - y))| = |Real.sin (π * |x - y|)| by
    rcases le_total 0 (x - y) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]]
  unfold circleDist; rcases le_total |x - y| (1 - |x - y|) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, mul_sub, mul_one, Real.sin_pi_sub]
private lemma norm_mul_exp_neg_I (z : ℂ) (μ : ℝ) : ‖z * exp (-((μ : ℂ) * I))‖ = ‖z‖ := by
  rw [show -((μ : ℂ) * I) = (((-μ : ℝ) : ℂ) * I) by push_cast; ring, norm_mul,
    norm_exp_ofReal_mul_I, mul_one]
private lemma rot_mul_exp_re_im (z : ℂ) (μ : ℝ) :
    let w : ℂ := z * exp (-((μ : ℂ) * I)); let φ : ℝ := 2 * π * dyadicAngle z - π - μ
    w.re = ‖z‖ * Real.cos φ ∧ w.im = ‖z‖ * Real.sin φ := by
  intro w φ; rw [show w = (‖z‖ : ℂ) * exp ((φ : ℂ) * I) by
    dsimp only [w, φ]; conv_lhs => rw [eq_norm_mul_exp_dyadicAngle z]
    rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring, exp_mul_I]
  exact ⟨by simp [mul_re, cos_ofReal_re, sin_ofReal_im],
    by simp [mul_im, cos_ofReal_im, sin_ofReal_re]⟩
private lemma arg_rot_eq {m k : ℕ} {z : ℂ} (hz : z ≠ 0) {α : ℝ} {c : ℤ} (hα : α ∈ Ioc (-π) π)
    (h : 2 * π * (dyadicAngle z - ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m + 1)) =
      α + (c : ℝ) * (2 * π)) : arg (z * rotC m k) = α := by
  set μ : ℝ := -π + 2 * π * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m + 1)
  have hphi : 2 * π * dyadicAngle z - π - μ = α + (c : ℝ) * (2 * π) := by
    rw [← h]; dsimp only [μ]; ring
  rw [show z * rotC m k = (‖z‖ : ℂ) * (cos α + sin α * I) by
    dsimp only [rotC]
    rw [show -π + 2 * π * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m + 1) = μ from rfl]
    apply Complex.ext
    · simp [(rot_mul_exp_re_im z μ).1, hphi, Real.cos_add_int_mul_two_pi, mul_re, cos_ofReal_re,
        sin_ofReal_im]
    · simp [(rot_mul_exp_re_im z μ).2, hphi, Real.sin_add_int_mul_two_pi, mul_im, cos_ofReal_im,
        sin_ofReal_re]]
  exact arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hz) hα
/-- Branch-cut-free smooth angular dyadic bump $\psi_{n,k}$ on $\mathbb{C} \setminus \{0\}$. -/
noncomputable def angularBump (n k : ℕ) (z : ℂ) : ℝ := if n = 0 then 1 else
  let μ : ℝ := -π + 2 * π * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n
  let θ : ℝ := arg (z * exp (-((μ : ℂ) * I)))
  let h : ℝ := π * (1 / 2 : ℝ) ^ n; let δ : ℝ := (1 / 16 : ℝ) * (2 * π * (1 / 2 : ℝ) ^ n)
  smoothTransition ((θ + h + δ) / (2 * δ)) * smoothTransition ((h + δ - θ) / (2 * δ))
/-- Definitional unfolding of `Complex.angularBump`. -/
theorem angularBump_def (n k : ℕ) (z : ℂ) : angularBump n k z = if n = 0 then 1 else
    let μ : ℝ := -π + 2 * π * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n
    let θ : ℝ := arg (z * exp (-((μ : ℂ) * I)))
    let h : ℝ := π * (1 / 2 : ℝ) ^ n; let δ : ℝ := (1 / 16 : ℝ) * (2 * π * (1 / 2 : ℝ) ^ n)
    smoothTransition ((θ + h + δ) / (2 * δ)) * smoothTransition ((h + δ - θ) / (2 * δ)) := rfl
/-- Nonnegativity of `Complex.angularBump`. -/
theorem angularBump_nonneg (n k : ℕ) (z : ℂ) : 0 ≤ angularBump n k z := by
  rw [angularBump_def]; split_ifs; exacts [zero_le_one, mul_nonneg (st_nn _) (st_nn _)]
/-- Upper bound `angularBump n k z ≤ 1`. -/
theorem angularBump_le_one (n k : ℕ) (z : ℂ) : angularBump n k z ≤ 1 := by
  rw [angularBump_def]; split_ifs; exacts [le_rfl,
    (mul_le_mul_of_nonneg_left (st_le1 _) (st_nn _)).trans (by rw [mul_one]; exact st_le1 _)]
private lemma rot_re_ge_of_angularBump_ne_zero {m k : ℕ} {z : ℂ}
    (hne : angularBump (m + 1) k z ≠ 0) :
    ‖z‖ * Real.cos ((9 / 8 : ℝ) * π * (1 / 2 : ℝ) ^ (m + 1)) ≤ (z * rotC m k).re := by
  by_cases hz : z = 0; · subst hz; simp
  set μ : ℝ := -π + 2 * π * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m + 1)
  set w : ℂ := z * rotC m k; set θ₀ : ℝ := (9 / 8 : ℝ) * π * (1 / 2 : ℝ) ^ (m + 1)
  rw [angularBump_def] at hne
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hne
  have hwn : ‖w‖ = ‖z‖ := norm_mul_exp_neg_I z μ
  have hwne : w ≠ 0 := norm_ne_zero_iff.mp (hwn.symm ▸ norm_ne_zero_iff.mpr hz)
  have hδp : 0 < 2 * ((1 / 16 : ℝ) * (2 * π * (1 / 2 : ℝ) ^ (m + 1))) := by positivity
  have h1 : 0 < arg w + θ₀ := by
    have := (div_pos_iff_of_pos_right hδp).mp
      (not_le.mp (Real.smoothTransition.zero_iff_nonpos.not.mp (left_ne_zero_of_mul hne)))
    dsimp only [w, rotC, θ₀]; linarith
  have h2 : 0 < θ₀ - arg w := by
    have := (div_pos_iff_of_pos_right hδp).mp
      (not_le.mp (Real.smoothTransition.zero_iff_nonpos.not.mp (right_ne_zero_of_mul hne)))
    dsimp only [w, rotC, θ₀]; linarith
  have hcos : Real.cos θ₀ ≤ w.re / ‖z‖ := by
    rw [← hwn, ← cos_arg hwne, ← Real.cos_abs (arg w)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by dsimp only [θ₀]; nlinarith [Real.pi_pos, hp_succ_le m])
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  linarith [(le_div_iff₀ (norm_pos_iff.mpr hz)).mp hcos]
private lemma cos_nine_eighths_gt_neg_half (m : ℕ) :
    -(1 / 2 : ℝ) < Real.cos ((9 / 8 : ℝ) * π * (1 / 2 : ℝ) ^ (m + 1)) := by
  rw [← show Real.cos (2 * π / 3) = -(1 / 2 : ℝ) by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]]
  exact Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos, hp_succ_le m]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos, hp_succ_le m])
private lemma angularBump_ev_zero_of_rot_re_lt {m k : ℕ} {z : ℂ}
    (hlt : (z * rotC m k).re < ‖z‖ * Real.cos ((9 / 8 : ℝ) * π * (1 / 2 : ℝ) ^ (m + 1))) :
    angularBump (m + 1) k =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
  have hopen : IsOpen {u : ℂ |
      (u * rotC m k).re < ‖u‖ * Real.cos ((9 / 8 : ℝ) * π * (1 / 2 : ℝ) ^ (m + 1))} :=
    isOpen_lt (continuous_re.comp (continuous_id.mul continuous_const))
      (continuous_norm.mul continuous_const)
  filter_upwards [hopen.mem_nhds hlt] with u hu
  by_contra hne; linarith [rot_re_ge_of_angularBump_ne_zero hne]
/-- Smoothness (`C^2`) of `Complex.angularBump n k` at every `z ≠ 0`. -/
theorem contDiffAt_angularBump (n k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (angularBump n k) z := by
  rcases n with _ | m
  · rw [show angularBump 0 k = fun _ ↦ (1 : ℝ) by ext w; simp [angularBump_def]]
    exact contDiffAt_const
  · set μ : ℝ := -π + 2 * π * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m + 1)
    set c : ℂ := exp (-((μ : ℂ) * I)); set h : ℝ := π * (1 / 2 : ℝ) ^ (m + 1)
    set δ : ℝ := (1 / 16 : ℝ) * (2 * π * (1 / 2 : ℝ) ^ (m + 1)); by_cases hw : z * c ∈ slitPlane
    · have hθ : ContDiffAt ℝ 2 (fun u : ℂ ↦ arg (u * c)) z := by
        simp_rw [← log_im]; exact imCLM.contDiff.contDiffAt.comp z
          (((contDiffAt_log hw).comp z (contDiffAt_id.mul contDiffAt_const)).restrict_scalars ℝ)
      have hf1 : ContDiffAt ℝ 2 (fun u ↦ smoothTransition ((arg (u * c) + h + δ) / (2 * δ))) z :=
        Real.smoothTransition.contDiffAt.comp z
          (((hθ.add contDiffAt_const).add contDiffAt_const).div_const _)
      have hf2 : ContDiffAt ℝ 2 (fun u ↦ smoothTransition ((h + δ - arg (u * c)) / (2 * δ))) z :=
        Real.smoothTransition.contDiffAt.comp z ((contDiffAt_const.sub hθ).div_const _)
      convert hf1.mul hf2 using 1
      ext u; rw [angularBump_def]; simp only [Nat.succ_ne_zero, ↓reduceIte]; rfl
    · have hwne : z * c ≠ 0 :=
        norm_ne_zero_iff.mp ((norm_mul_exp_neg_I z μ).symm ▸ norm_ne_zero_iff.mpr hz)
      have harg : arg (z * c) = π := by
        by_contra hne; exact hw (mem_slitPlane_iff_arg.mpr ⟨hne, hwne⟩)
      have hre : (z * c).re = -‖z‖ := by
        have := cos_arg hwne; rw [harg, Real.cos_pi, norm_mul_exp_neg_I] at this
        linarith [(eq_div_iff (norm_pos_iff.mpr hz).ne').mp this]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (angularBump_ev_zero_of_rot_re_lt
          (by nlinarith [cos_nine_eighths_gt_neg_half m, norm_pos_iff.mpr hz]))
/-- Exact angular partition of unity: `∑ k ∈ Finset.range (2 ^ n), angularBump n k z = 1`. -/
theorem sum_angularBump_eq_one (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ∑ k ∈ Finset.range (2 ^ n), angularBump n k z = 1 := by
  rcases n with _ | m; · simp [angularBump_def]
  set N : ℕ := 2 ^ (m + 1); set p : ℝ := (1 / 2 : ℝ) ^ (m + 1)
  set h : ℝ := π * p; set δ : ℝ := (1 / 16 : ℝ) * (2 * π * p); let g : ℝ → ℝ := fun θ ↦
    smoothTransition ((θ + h + δ) / (2 * δ)) * smoothTransition ((h + δ - θ) / (2 * δ))
  have hg : ∀ j, angularBump (m + 1) j z =
      g (arg (z * exp (-(((-π + 2 * π * ((j : ℝ) + 1 / 2) * p : ℝ) : ℂ) * I)))) := fun j ↦ by
    rw [angularBump_def]; simp only [Nat.succ_ne_zero, ↓reduceIte]; rfl
  have hN2 : 2 ≤ N :=
    (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hp : 0 < p := hp_pos (m + 1); have hple : p ≤ 1 / 2 := hp_succ_le m
  have hNp : (N : ℝ) * p = 1 := by
    dsimp only [N, p]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm]; exact hp_mul_two _
  set t : ℝ := dyadicAngle z; have ht := dyadicAngle_mem_Ico z
  set s : ℝ := (N : ℝ) * t + (N : ℝ) - 1 / 2; have hs_nn : 0 ≤ s := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    dsimp only [s]; nlinarith [ht.1]
  set q : ℕ := Nat.floor s; set qd : ℕ := q / N; set k₁ : ℕ := q % N; set k₂ : ℕ := (k₁ + 1) % N
  have hk₁ : k₁ < N := Nat.mod_lt _ (by omega); have hk₂ : k₂ < N := Nat.mod_lt _ (by omega)
  have hne : k₁ ≠ k₂ := fun h ↦ by
    dsimp only [k₂] at h; by_cases hw : k₁ + 1 = N
    · rw [hw, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  set u : ℝ := (s - (q : ℝ)) * p
  have hu_nn : 0 ≤ u := mul_nonneg (sub_nonneg.mpr (Nat.floor_le hs_nn)) hp.le
  have hu_lt : u < p := by nlinarith [Nat.lt_floor_add_one s]
  have hqd : (q : ℝ) = (k₁ : ℝ) + (qd : ℝ) * (N : ℝ) := by
    have hdm := (Nat.div_add_mod q N).symm; rw [mul_comm] at hdm
    exact_mod_cast (show q = k₁ + qd * N by dsimp only [k₁, qd]; omega)
  have htu : t - ((k₁ : ℝ) + 1 / 2) * p = u + ((qd : ℝ) - 1) := by
    have h1 : u = ((N : ℝ) * t + (N : ℝ) - 1 / 2 - ((k₁ : ℝ) + (qd : ℝ) * (N : ℝ))) * p := by
      dsimp only [u, s]; rw [← hqd]
    linear_combination -h1 - (t + 1 - (qd : ℝ)) * hNp
  have hδp : 0 < 2 * δ := by dsimp only [δ]; positivity
  have h2h : 2 * h ≤ π := by dsimp only [h]; nlinarith [Real.pi_pos]
  have hδh : δ = h / 8 := by dsimp only [h, δ]; ring
  have hg_zero : ∀ {j : ℕ} {x : ℝ} {c : ℤ},
      2 * π * (t - ((j : ℝ) + 1 / 2) * p) = x + (c : ℝ) * (2 * π) →
      -2 * π + 2 * h ≤ x → x ≤ -(2 * h) → angularBump (m + 1) j z = 0 :=
    fun {j x c} hEq hlo hhi ↦ by
      rw [hg]; by_cases hx : -π < x
      · rw [arg_rot_eq hz ⟨hx, by linarith [Real.pi_pos]⟩ hEq]
        exact mul_eq_zero_of_left (st0 (div_nonpos_of_nonpos_of_nonneg (by linarith) hδp.le)) _
      · push Not at hx
        rw [arg_rot_eq hz (α := x + 2 * π) ⟨by linarith [Real.pi_pos], by linarith⟩ (c := c - 1)
          (by rw [hEq, Int.cast_sub, Int.cast_one]; ring)]
        exact mul_eq_zero_of_right _ (st0 (div_nonpos_of_nonpos_of_nonneg (by linarith) hδp.le))
  have hshift : ∀ j < N, ∃ c : ℤ,
      t - ((j : ℝ) + 1 / 2) * p = (u - (((j + N - k₁) % N : ℕ) : ℝ) * p) + (c : ℝ) :=
    fun j hj ↦ by
      by_cases hle : k₁ ≤ j
      · refine ⟨(qd : ℤ) - 1, ?_⟩
        rw [show (j + N - k₁) % N = j - k₁ by
          rw [show j + N - k₁ = j - k₁ + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)],
          Nat.cast_sub hle, Int.cast_sub, Int.cast_natCast, Int.cast_one]; linarith
      · refine ⟨(qd : ℤ), ?_⟩
        rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega), Nat.cast_add, Int.cast_natCast]
        linear_combination htu + hNp
  have hzero : ∀ j ∈ Finset.range N, j ≠ k₁ → j ≠ k₂ → angularBump (m + 1) j z = 0 := by
    intro j hj hj1 hj2; rw [Finset.mem_range] at hj; obtain ⟨c, hc⟩ := hshift j hj
    set r : ℕ := (j + N - k₁) % N; have hr2 : (2 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (show 2 ≤ r by
        dsimp only [r]; by_cases hle : k₁ ≤ j
        · rw [show j + N - k₁ = j - k₁ + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
          by_contra hlt; exact hj2 (by dsimp only [k₂]; rw [show k₁ + 1 = j by omega,
            Nat.mod_eq_of_lt hj])
        · rw [Nat.mod_eq_of_lt (by omega)]
          by_contra hlt; have : k₁ + 1 = N ∧ j = 0 := by omega
          exact hj2 (by dsimp only [k₂]; rw [this.1, Nat.mod_self, this.2]))
    have hrN : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.mod_lt _ (by omega : 0 < N)
    exact hg_zero (x := 2 * π * (u - (r : ℝ) * p)) (c := c) (by rw [hc]; ring)
      (by dsimp only [h]; nlinarith [Real.pi_pos]) (by dsimp only [h]; nlinarith [Real.pi_pos])
  rw [← Finset.sum_subset (show ({k₁, k₂} : Finset ℕ) ⊆ Finset.range N from by
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_range.mpr hk₁
    · exact Finset.mem_range.mpr ((Finset.mem_singleton.mp hj) ▸ hk₂))
    (fun j hj hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hzero j hj hnot.1 hnot.2), Finset.sum_pair hne]
  set α : ℝ := 2 * π * u; have hα_nn : 0 ≤ α := mul_nonneg (by positivity) hu_nn
  have hα_lt : α < 2 * h := by dsimp only [α, h]; nlinarith [Real.pi_pos]
  obtain ⟨c₂, hc₂⟩ := hshift k₂ hk₂; rw [show (k₂ + N - k₁) % N = 1 by
    by_cases hw : k₁ + 1 = N
    · have hk2 : k₂ = 0 := by dsimp only [k₂]; rw [hw, Nat.mod_self]
      rw [hk2, zero_add, show N - k₁ = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · have hk2 : k₂ = k₁ + 1 := by dsimp only [k₂]; exact Nat.mod_eq_of_lt (by omega)
      rw [hk2, show k₁ + 1 + N - k₁ = 1 + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)], Nat.cast_one, one_mul] at hc₂
  rw [show angularBump (m + 1) k₁ z = smoothTransition ((h + δ - α) / (2 * δ)) by
    rw [hg k₁, arg_rot_eq (m := m) (k := k₁) (α := α) hz ⟨by linarith [Real.pi_pos], by linarith⟩
      (c := (qd : ℤ) - 1)
      (by rw [htu, Int.cast_sub, Int.cast_natCast, Int.cast_one]; dsimp only [α]; ring)]
    dsimp only [g]; rw [st1 ((one_le_div hδp).mpr (by linarith)), one_mul]]
  by_cases hu0 : u = 0
  · rw [show α = 0 by dsimp only [α]; rw [hu0, mul_zero], sub_zero,
      st1 ((one_le_div hδp).mpr (by linarith)), hg_zero (j := k₂) (x := -(2 * h)) (c := c₂)
        (by rw [hc₂, hu0, zero_sub]; dsimp only [h]; ring) (by linarith) le_rfl, add_zero]
  · have hα_pos : 0 < α := mul_pos (by positivity) (lt_of_le_of_ne hu_nn (Ne.symm hu0))
    have hδne : δ ≠ 0 := by linarith
    rw [hg k₂, arg_rot_eq hz (α := α - 2 * h) ⟨by linarith, by linarith [Real.pi_pos]⟩ (c := c₂)
      (by rw [hc₂]; dsimp only [α, h]; ring)]
    dsimp only [g]; rw [show smoothTransition ((h + δ - (α - 2 * h)) / (2 * δ)) = 1 from
        st1 ((one_le_div hδp).mpr (by linarith)), mul_one,
      show (α - 2 * h + h + δ) / (2 * δ) = 1 - (h + δ - α) / (2 * δ) by
        field_simp [hδne]; ring, smoothTransition_add_one_sub]
/-- Smooth compactly supported dyadic cell bump $\chi_{n,k}(z)$. -/
noncomputable def cellBump (n k : ℕ) (z : ℂ) : ℝ := radialBump n ‖z‖ * angularBump n k z
/-- Definitional unfolding of `Complex.cellBump`. -/
theorem cellBump_def (n k : ℕ) (z : ℂ) :
    cellBump n k z = radialBump n ‖z‖ * angularBump n k z := rfl
/-- Smoothness (`C^2`) of `Complex.cellBump n k` on all of `ℂ`. -/
theorem contDiff_cellBump (n k : ℕ) : ContDiff ℝ 2 (cellBump n k) := by
  rw [contDiff_iff_contDiffAt]; intro z; by_cases hz : z = 0
  · subst hz; rcases n with _ | m
    · rw [show cellBump 0 k = fun w ↦ radialBump 0 ‖w‖ by
        ext w; simp [cellBump_def, angularBump_def]]
      exact ((contDiff_radialBump_norm 0).of_le (by simp)).contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [radialBump_norm_ev_const (m + 1)] with w hw
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hw; rw [cellBump_def, hw, zero_mul]
  · exact (((contDiff_radialBump_norm n).of_le (by simp)).contDiffAt).mul
      (contDiffAt_angularBump n k hz)
/-- Nonnegativity of `Complex.cellBump`. -/
theorem cellBump_nonneg (n k : ℕ) (z : ℂ) : 0 ≤ cellBump n k z :=
  mul_nonneg (radialBump_nonneg n ‖z‖) (angularBump_nonneg n k z)
/-- Upper bound `cellBump n k z ≤ 1`. -/
theorem cellBump_le_one (n k : ℕ) (z : ℂ) : cellBump n k z ≤ 1 := by
  rw [cellBump_def]; nlinarith [radialBump_nonneg n ‖z‖, radialBump_le_one n ‖z‖,
    angularBump_nonneg n k z, angularBump_le_one n k z]
private lemma norm_le_of_mem_tsupport_cellBump {n k : ℕ} {z : ℂ}
    (hz : z ∈ tsupport (cellBump n k)) : ‖z‖ ≤ 1 - (15 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
  mem_closedBall_zero_iff.mp (closure_minimal (fun _ hw ↦ mem_closedBall_zero_iff.mpr <| by
    by_contra hgt; push Not at hgt
    exact hw (by rw [cellBump_def, radialBump_eq_zero_of_ge n hgt.le, zero_mul]))
    isClosed_closedBall hz)
private lemma norm_ge_of_mem_tsupport_cellBump {n k : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ tsupport (cellBump n k)) : 1 - (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ n ≤ ‖z‖ :=
  closure_minimal (fun _ hw ↦ by
    change 1 - (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ n ≤ _; by_contra hlt; push Not at hlt
    exact hw (by rw [cellBump_def, radialBump_eq_zero_of_le hn hlt.le, zero_mul]))
    (isClosed_le continuous_const continuous_norm) hz
/-- The topological support of `Complex.cellBump n k` lies strictly inside `ball (0 : ℂ) 1`. -/
theorem tsupport_cellBump_subset_ball (n k : ℕ) : tsupport (cellBump n k) ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ mem_ball_zero_iff.mpr <| by
    linarith [norm_le_of_mem_tsupport_cellBump hz, hp_pos (n + 1)]
/-- Compact support of `Complex.cellBump n k`. -/
theorem hasCompactSupport_cellBump (n k : ℕ) : HasCompactSupport (cellBump n k) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) (1 - (15 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))) fun _ hz ↦
    mem_closedBall_zero_iff.mpr (norm_le_of_mem_tsupport_cellBump (subset_tsupport _ hz))
private lemma rot_re_ge_of_mem_tsupport_cellBump {m k : ℕ} {z : ℂ}
    (hz : z ∈ tsupport (cellBump (m + 1) k)) :
    ‖z‖ * Real.cos ((9 / 8 : ℝ) * π * (1 / 2 : ℝ) ^ (m + 1)) ≤ (z * rotC m k).re :=
  closure_minimal (fun _ hw ↦ rot_re_ge_of_angularBump_ne_zero fun h0 ↦
      (Function.mem_support.mp hw) (by rw [cellBump_def, h0, mul_zero]))
    (isClosed_le (continuous_norm.mul continuous_const)
      (continuous_re.comp (continuous_id.mul continuous_const))) hz
private lemma circleDist_dyadicAngle_le_of_mem_tsupport_cellBump {m k : ℕ}
    (hk : k < 2 ^ (m + 1)) {z : ℂ} (hz : z ∈ tsupport (cellBump (m + 1) k)) :
    circleDist (dyadicAngle z) (((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m + 1)) ≤
      (9 / 16 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
  set n := m + 1; set μ : ℝ := -π + 2 * π * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n
  set d := dyadicAngle z - ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n; have hz_pos : 0 < ‖z‖ := by
    linarith [norm_ge_of_mem_tsupport_cellBump (by omega : 1 ≤ n) hz, hp_succ_le m]
  have hcos_cd : Real.cos (2 * π * d) =
      Real.cos (2 * π * circleDist (dyadicAngle z) (((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n)) := by
    rw [show Real.cos (2 * π * d) = Real.cos (2 * π * |d|) by
      rcases le_total 0 d with h | h; · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]]
    unfold circleDist; rcases le_total |d| (1 - |d|) with h | h; · rw [min_eq_left h]
    · rw [min_eq_right h, show 2 * π * (1 - |d|) = -(2 * π * |d|) + 2 * π by ring,
        Real.cos_add_two_pi, Real.cos_neg]
  have hcos : Real.cos ((9 / 8 : ℝ) * π * (1 / 2 : ℝ) ^ n) ≤
      Real.cos (2 * π * circleDist (dyadicAngle z) (((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n)) := by
    rw [← hcos_cd, show 2 * π * d = 2 * π * dyadicAngle z - π - μ by dsimp only [d, μ]; ring]
    exact le_of_mul_le_mul_left ((rot_mul_exp_re_im z μ).1 ▸ rot_re_ge_of_mem_tsupport_cellBump hz)
      hz_pos
  have hnn := circleDist_nonneg (dyadicAngle_mem_Ico z) (center_mem_Ico hk)
  have hle := circleDist_le_half (dyadicAngle z) (((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n)
  by_contra hgt; push Not at hgt
  linarith [Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos, hp_succ_le m]⟩
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (show (9 / 8 : ℝ) * π * (1 / 2 : ℝ) ^ n <
      2 * π * circleDist (dyadicAngle z) (((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n) by
      nlinarith [Real.pi_pos])]
/-- Positivity of `Complex.cellBump n k` on `dyadicCellTop n k`. -/
theorem cellBump_pos_of_mem_dyadicCellTop {n k : ℕ} {z : ℂ} (hz : z ∈ dyadicCellTop n k) :
    0 < cellBump n k z := by
  have hr := dyadicRadGen_bounds (mem_ball_zero_iff.mp hz.1); rw [hz.2.1] at hr
  have hrad : 0 < radialBump n ‖z‖ := by
    rcases n with _ | m
    · rw [radialBump_def]; simp only [↓reduceIte]; rw [radialStep_def]
      linarith [Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (by positivity)).mpr
        (by norm_num at hr ⊢; linarith) : (‖z‖ - (1 - (1 / 2 : ℝ) ^ 1 -
        (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ 1)) / (2 * (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ 1) < 1)]
    · rw [radialBump_def]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hmid : ‖z‖ ≤ 1 - (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ (m + 2)
      · rw [radialStep_eq_zero_of_le (m + 2) hmid, sub_zero]
        exact Real.smoothTransition.pos_of_pos
          (div_pos (by linarith [hr.2, hp_pos (m + 1)]) (by positivity))
      · push Not at hmid; rw [pow_succ] at hmid
        rw [radialStep_eq_one_of_ge (m + 1) (by linarith [hp_pos (m + 1)]), radialStep_def]
        linarith [Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (by positivity)).mpr
          (by linarith [hr.1, hp_pos (m + 2)]) : (‖z‖ - (1 - (1 / 2 : ℝ) ^ (m + 2) -
            (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (m + 2))) /
            (2 * (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (m + 2)) < 1)]
  have hang : 0 < angularBump n k z := by
    have hkb := dyadicAngIdx_bounds n z; rw [hz.2.2] at hkb; rcases n with _ | m
    · simp [angularBump_def]
    · have hpow := hp_succ_le m
      have hz_ne : z ≠ 0 := fun h0 ↦ by
        subst h0; simp only [norm_zero, sub_zero] at hr; linarith [hr.2]
      set α : ℝ := 2 * π * (dyadicAngle z - ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m + 1))
      have hlo : -(π * (1 / 2 : ℝ) ^ (m + 1)) ≤ α := by
        dsimp only [α]; nlinarith [Real.pi_pos, hkb.2.1]
      have hhi : α < π * (1 / 2 : ℝ) ^ (m + 1) := by
        dsimp only [α]; nlinarith [Real.pi_pos, hkb.2.2]
      rw [angularBump_def]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [arg_rot_eq hz_ne (α := α) ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        (c := 0) (by simp [α])]
      have hδ : 0 < (1 / 16 : ℝ) * (2 * π * (1 / 2 : ℝ) ^ (m + 1)) := by positivity
      exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by positivity)))
        (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by positivity)))
  rw [cellBump_def]; exact mul_pos hrad hang
/-- `tsupport (cellBump n k) ⊆ ball 0 1` and lies within `ρ ≤ 999 / 1000` of `dyadicCellTop n k`. -/
theorem pseudoHyperbolicExpr_le_of_mem_tsupport_cellBump {n k : ℕ} (hk : k < 2 ^ n)
    {z w : ℂ} (hz : z ∈ tsupport (cellBump n k)) (hw : w ∈ dyadicCellTop n k) :
    z ∈ ball (0 : ℂ) 1 ∧ pseudoHyperbolicExpr z w ≤ 999 / 1000 := by
  have hzb := tsupport_cellBump_subset_ball n k hz; refine ⟨hzb, ?_⟩
  have hzl : ‖z‖ < 1 := mem_ball_zero_iff.mp hzb; have hwl : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have hwr := dyadicRadGen_bounds hwl; rw [hw.2.1] at hwr
  have hze := norm_le_of_mem_tsupport_cellBump hz
  have hdp := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hzl.le hwl
  suffices h1s : (1999 / 1000000 : ℝ) ≤ 1 - pseudoHyperbolicExpr z w ^ 2 by
    exact (sq_le_sq₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) (by norm_num)).mp
      (by norm_num at h1s ⊢; linarith)
  rw [one_sub_pseudoHyperbolicExpr_sq hzl hwl]
  have hsm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 1 - ‖z‖ ^ 2 → b ≤ 1 - ‖w‖ ^ 2 →
      (1999 / 1000000 : ℝ) ≤ a * b / 4 →
      (1999 / 1000000 : ℝ) ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - conj w * z‖ ^ 2 :=
    fun a b _ hb hza hwb hab ↦ by
      have hd2 : ‖1 - conj w * z‖ ≤ 2 := (norm_sub_le _ _).trans
        (by rw [norm_one, norm_mul, norm_conj]; nlinarith [norm_nonneg w, norm_nonneg z])
      linarith [(div_le_div_of_nonneg_right (mul_le_mul hza hwb hb (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2 ^ 2)).trans (div_le_div_of_nonneg_left
        (mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w]))
        (pow_pos hdp 2) (pow_le_pow_left₀ hdp.le hd2 2))]
  rcases n with _ | _ | m'
  · exact hsm (15 / 32) (3 / 4) (by norm_num) (by norm_num)
      (by norm_num at hze; nlinarith [norm_nonneg z])
      (by norm_num at hwr; nlinarith [norm_nonneg w]) (by norm_num)
  · exact hsm (15 / 64) (7 / 16) (by norm_num) (by norm_num)
      (by norm_num at hze; nlinarith [norm_nonneg z])
      (by norm_num at hwr; nlinarith [norm_nonneg w]) (by norm_num)
  · set n := m' + 2; set p : ℝ := (1 / 2 : ℝ) ^ n; have hp := hp_pos n
    have hpl : p ≤ 1 / 4 := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_add_left 2 m')).trans_eq (by norm_num)
    have hzg := norm_ge_of_mem_tsupport_cellBump (by omega : 1 ≤ n) hz
    have hwb := dyadicAngIdx_bounds n w; rw [hw.2.2] at hwb
    have hcd : circleDist (dyadicAngle z) (dyadicAngle w) ≤ (17 / 16 : ℝ) * p :=
      (circleDist_triangle (dyadicAngle_mem_Ico z) (center_mem_Ico hk)
        (dyadicAngle_mem_Ico w)).trans (by
        have h1 := circleDist_dyadicAngle_le_of_mem_tsupport_cellBump (m := m' + 1) hk hz
        have h2 := circleDist_angIdx_le n w; rw [hw.2.2, circleDist_comm] at h2; linarith)
    have hzw : ‖z - w‖ ≤ 10 * p := by
      let ez := exp (((2 * π * dyadicAngle z - π : ℝ) : ℂ) * I)
      let ew := exp (((2 * π * dyadicAngle w - π : ℝ) : ℂ) * I); have hdr : |‖z‖ - ‖w‖| ≤ p := by
        rw [pow_succ] at hwr hze; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hed : ‖ez - ew‖ ≤ (17 / 2 : ℝ) * p := by
        rw [norm_exp_two_pi_sub_eq]
        have hnn := circleDist_nonneg (dyadicAngle_mem_Ico z) (dyadicAngle_mem_Ico w)
        have hs := Real.abs_sin_le_abs (x := π * circleDist (dyadicAngle z) (dyadicAngle w))
        rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hnn)] at hs; nlinarith [Real.pi_lt_four]
      have ht : ‖z - w‖ ≤ ‖((‖z‖ - ‖w‖ : ℝ) : ℂ) * ez‖ + ‖(‖w‖ : ℂ) * (ez - ew)‖ := by
        rw [show z - w = ((‖z‖ - ‖w‖ : ℝ) : ℂ) * ez + (‖w‖ : ℂ) * (ez - ew) by
          conv_lhs => rw [eq_norm_mul_exp_dyadicAngle z, eq_norm_mul_exp_dyadicAngle w]
          dsimp only [ez, ew]; push_cast; ring]; exact norm_add_le _ _
      rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs, mul_one,
        Complex.norm_of_nonneg (norm_nonneg w)] at ht; nlinarith [norm_nonneg (ez - ew)]
    have hden : ‖1 - conj w * z‖ ≤ 12 * p := by
      have ht : ‖1 - conj w * z‖ ≤ ‖((1 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ + ‖conj w * (w - z)‖ := by
        rw [show 1 - conj w * z = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) + conj w * (w - z) by
          push_cast; rw [← mul_conj']; ring]; exact norm_add_le _ _
      rw [Complex.norm_of_nonneg (by nlinarith [norm_nonneg w]), norm_mul, norm_conj,
        norm_sub_rev w z] at ht
      nlinarith [norm_nonneg w, norm_nonneg (z - w), (hwr.2 : 1 - ‖w‖ ≤ p)]
    have hnum : (135 / 256 : ℝ) * p ^ 2 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      rw [pow_succ] at hze hwr
      linarith [mul_le_mul (show (45 / 64 : ℝ) * p ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])
        (show (3 / 4 : ℝ) * p ≤ 1 - ‖w‖ ^ 2 by nlinarith [norm_nonneg w])
        (by positivity) (by nlinarith [norm_nonneg z])]
    have h1 := (div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (12 * p) ^ 2)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by nlinarith [norm_nonneg z])
        (by nlinarith [norm_nonneg w])) (pow_pos hdp 2) (pow_le_pow_left₀ hdp.le hden 2))
    have hp' : p ≠ 0 := hp.ne'; rw [show (135 / 256 : ℝ) * p ^ 2 / (12 * p) ^ 2 = 15 / 4096 by
      field_simp [hp']; norm_num] at h1; linarith
/-- `cellBump n k z ≠ 0` implies `z ∈ ball 0 1` and `ρ(z, w) ≤ 999 / 1000` on `dyadicCellTop`. -/
theorem pseudoHyperbolicExpr_le_of_cellBump_ne_zero {n k : ℕ} (hk : k < 2 ^ n)
    {z w : ℂ} (hz : cellBump n k z ≠ 0) (hw : w ∈ dyadicCellTop n k) :
    z ∈ ball (0 : ℂ) 1 ∧ pseudoHyperbolicExpr z w ≤ 999 / 1000 :=
  pseudoHyperbolicExpr_le_of_mem_tsupport_cellBump hk (subset_tsupport _ hz) hw
/-- Integer adjacency relation between polar dyadic cells `(n₁, k₁)` and `(n₂, k₂)`. -/
def dyadicCellAdj (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 = q.2 ∨ (p.2 + 1) % 2 ^ p.1 = q.2 ∨ (q.2 + 1) % 2 ^ p.1 = p.2)) ∨
  (p.1 = q.1 + 1 ∧
    (p.2 / 2 = q.2 ∨ (p.2 / 2 + 1) % 2 ^ q.1 = q.2 ∨ (q.2 + 1) % 2 ^ q.1 = p.2 / 2)) ∨
  (q.1 = p.1 + 1 ∧ (q.2 / 2 = p.2 ∨ (q.2 / 2 + 1) % 2 ^ p.1 = p.2 ∨ (p.2 + 1) % 2 ^ p.1 = q.2 / 2))
/-- Explicit characterization of `Complex.dyadicCellAdj`. -/
@[simp]
theorem dyadicCellAdj_iff (p q : ℕ × ℕ) : dyadicCellAdj p q ↔
    (p.1 = q.1 ∧ (p.2 = q.2 ∨ (p.2 + 1) % 2 ^ p.1 = q.2 ∨ (q.2 + 1) % 2 ^ p.1 = p.2)) ∨
    (p.1 = q.1 + 1 ∧
      (p.2 / 2 = q.2 ∨ (p.2 / 2 + 1) % 2 ^ q.1 = q.2 ∨ (q.2 + 1) % 2 ^ q.1 = p.2 / 2)) ∨
    (q.1 = p.1 + 1 ∧
      (q.2 / 2 = p.2 ∨ (q.2 / 2 + 1) % 2 ^ p.1 = p.2 ∨ (p.2 + 1) % 2 ^ p.1 = q.2 / 2)) := Iff.rfl
private lemma mod_pred_of_succ_mod_eq {N a b : ℕ} (hN : 0 < N) (ha : a < N)
    (h : (a + 1) % N = b) : (b + N - 1) % N = a := by
  by_cases hw : a + 1 = N
  · rw [← h, hw, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show b = a + 1 by rw [← h, Nat.mod_eq_of_lt (by omega)],
      show a + 1 + N - 1 = a + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
/-- Overlapping topological supports of `Complex.cellBump` imply integer cell adjacency. -/
theorem dyadicCellAdj_of_mem_tsupport_cellBump_inter {n₁ k₁ n₂ k₂ : ℕ}
    (hk₁ : k₁ < 2 ^ n₁) (hk₂ : k₂ < 2 ^ n₂) {z : ℂ}
    (hz₁ : z ∈ tsupport (cellBump n₁ k₁)) (hz₂ : z ∈ tsupport (cellBump n₂ k₂)) :
    dyadicCellAdj (n₁, k₁) (n₂, k₂) := by
  have hcl : ∀ {a b ka kb : ℕ}, z ∈ tsupport (cellBump a ka) → z ∈ tsupport (cellBump b kb) →
      b ≤ a + 1 := fun {a b _ _} ha hb ↦ by
    by_contra hgt; push Not at hgt; have hp : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
    rw [pow_succ (1 / 2 : ℝ) (a + 1)] at hp
    linarith [norm_le_of_mem_tsupport_cellBump ha, norm_ge_of_mem_tsupport_cellBump (by omega) hb,
      hp_pos (a + 1)]
  have h12 := hcl hz₂ hz₁; have h21 := hcl hz₁ hz₂
  have hst : ∀ {m a b : ℕ}, a < 2 ^ (m + 1) → b < 2 ^ m → z ∈ tsupport (cellBump (m + 1) a) →
      z ∈ tsupport (cellBump m b) → a / 2 = b ∨ (a / 2 + 1) % 2 ^ m = b ∨
      (b + 1) % 2 ^ m = a / 2 := fun {m a b} ha hb ha' hb' ↦ by
    have hq : a / 2 < 2 ^ m :=
      (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by simpa [pow_succ] using ha)
    rcases m with _ | m'; · simp at hq hb; omega
    · have hda := circleDist_dyadicAngle_le_of_mem_tsupport_cellBump (m := m' + 1) ha ha'
      have hdb := circleDist_dyadicAngle_le_of_mem_tsupport_cellBump (m := m') hb hb'
      have hqa : circleDist (((a / 2 : ℕ) + 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m' + 1))
          (((a : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m' + 2)) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m' + 1) := by
        refine (min_le_left _ _).trans ?_
        have hd : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) + ((a % 2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod a 2).symm
        rw [pow_succ (1 / 2 : ℝ) (m' + 1), hd,
          show (((a / 2 : ℕ) : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m' + 1) -
            (2 * ((a / 2 : ℕ) : ℝ) + ((a % 2 : ℕ) : ℝ) + 1 / 2) *
              ((1 / 2 : ℝ) ^ (m' + 1) * (1 / 2)) =
            (1 / 2 - ((a % 2 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m' + 1)) by ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m' + 1)),
          show |(1 / 2 : ℝ) - ((a % 2 : ℕ) : ℝ)| = 1 / 2 by
            rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> norm_num]; linarith
      have ht1 := circleDist_triangle (center_mem_Ico hq) (center_mem_Ico ha)
        (dyadicAngle_mem_Ico z)
      have ht2 := circleDist_triangle (center_mem_Ico hq) (dyadicAngle_mem_Ico z)
        (center_mem_Ico hb)
      rw [circleDist_comm (dyadicAngle z)] at hda
      have hpe : (1 / 2 : ℝ) ^ (m' + 2) = (1 / 2 : ℝ) ^ (m' + 1) * (1 / 2) := pow_succ _ _
      exact ang_adj_of_circleDist_lt hq hb (by linarith [hp_pos (m' + 1)])
  rw [dyadicCellAdj_iff]; by_cases hEq : n₁ = n₂
  · subst hEq; left; refine ⟨rfl, ?_⟩; rcases n₁ with _ | m; · simp at hk₁ hk₂; omega
    · have hd1 := circleDist_dyadicAngle_le_of_mem_tsupport_cellBump hk₁ hz₁
      have hd2 := circleDist_dyadicAngle_le_of_mem_tsupport_cellBump hk₂ hz₂
      have ht := circleDist_triangle (center_mem_Ico hk₁) (dyadicAngle_mem_Ico z)
        (center_mem_Ico hk₂)
      rw [circleDist_comm _ (dyadicAngle z)] at ht
      exact ang_adj_of_circleDist_lt hk₁ hk₂ (by linarith [hp_pos (m + 1)])
  · rcases lt_or_gt_of_ne hEq with hlt | hgt
    · right; right; have h : n₂ = n₁ + 1 := by omega
      subst h; exact ⟨rfl, hst hk₂ hk₁ hz₂ hz₁⟩
    · right; left; have h : n₁ = n₂ + 1 := by omega
      subst h; exact ⟨rfl, hst hk₁ hk₂ hz₁ hz₂⟩
/-- Local finiteness: `z ∈ ball 0 1` lies in `tsupport (cellBump n k)` for at most `12` cells. -/
theorem exists_finset_card_le_twelve_tsupport_cellBump {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ 12 ∧
      ∀ n k : ℕ, k < 2 ^ n → z ∈ tsupport (cellBump n k) → (n, k) ∈ S := by
  classical
  let n₀ := dyadicRadGen z; have hrb := dyadicRadGen_bounds (mem_ball_zero_iff.mp hz)
  let gens : Finset ℕ := Finset.Icc (n₀ - 1) (n₀ + 1); let angs : ℕ → Finset (ℕ × ℕ) := fun n ↦
    let k₀ := dyadicAngIdx n z; {(n, k₀), (n, (k₀ + 1) % 2 ^ n), (n, (k₀ + 2 ^ n - 1) % 2 ^ n)}
  refine ⟨gens.biUnion angs, ?_, ?_⟩
  · have hg : gens.card ≤ 3 := by dsimp only [gens]; rw [Nat.card_Icc]; omega
    exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum (g := fun _ ↦ 3) fun n _ ↦ by
      dsimp only [angs]; exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (n, (dyadicAngIdx n z + 1) % 2 ^ n)
          {(n, (dyadicAngIdx n z + 2 ^ n - 1) % 2 ^ n)}
        simp only [Finset.card_singleton] at this; omega))).trans
      (by simp only [Finset.sum_const, smul_eq_mul]; omega)
  · intro n k hk hzm
    have hn_mem : n ∈ gens := Finset.mem_Icc.mpr ⟨by
      by_contra hlt; push Not at hlt; have hp : (1 / 2 : ℝ) ^ n₀ ≤ (1 / 2 : ℝ) ^ (n + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_succ (1 / 2 : ℝ) (n + 1)] at hp
      linarith [norm_le_of_mem_tsupport_cellBump hzm, hrb.2, hp_pos (n + 1)], by
      by_contra hgt; push Not at hgt; have hp : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n₀ + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_succ (1 / 2 : ℝ) (n₀ + 1)] at hp
      linarith [norm_ge_of_mem_tsupport_cellBump (by omega : 1 ≤ n) hzm, hrb.1, hp_pos (n₀ + 1)]⟩
    refine Finset.mem_biUnion.mpr ⟨n, hn_mem, ?_⟩
    have hadj : k = dyadicAngIdx n z ∨ (k + 1) % 2 ^ n = dyadicAngIdx n z ∨
        (dyadicAngIdx n z + 1) % 2 ^ n = k := by
      rcases n with _ | m; · have := (dyadicAngIdx_bounds 0 z).1; simp at hk this; omega
      · have hkb := dyadicAngIdx_bounds (m + 1) z
        have hd1 := circleDist_dyadicAngle_le_of_mem_tsupport_cellBump hk hzm
        have hd2 := circleDist_angIdx_le (m + 1) z
        have ht := circleDist_triangle (center_mem_Ico hk) (dyadicAngle_mem_Ico z)
          (center_mem_Ico hkb.1)
        rw [circleDist_comm _ (dyadicAngle z)] at ht
        exact ang_adj_of_circleDist_lt hk hkb.1 (by linarith [hp_pos (m + 1)])
    dsimp only [angs]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
    rcases hadj with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inr (mod_pred_of_succ_mod_eq (by positivity) hk h1).symm)
    · exact Or.inr (Or.inl h2.symm)
private lemma norm_fderiv_angularBump_le (n k : ℕ) {z : ℂ} (hz : 1 / 4 ≤ ‖z‖) :
    ‖fderiv ℝ (angularBump n k) z‖ ≤ 350 * stB * (2 : ℝ) ^ n := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hM := smoothTransitionDerivBound_pos; rcases n with _ | m
  · rw [show angularBump 0 k = fun _ ↦ (1 : ℝ) by ext w; simp [angularBump_def],
      fderiv_const_apply, norm_zero]; positivity
  · set μ : ℝ := -π + 2 * π * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ (m + 1)
    set c : ℂ := exp (-((μ : ℂ) * I)); set h : ℝ := π * (1 / 2 : ℝ) ^ (m + 1)
    set δ : ℝ := (1 / 16 : ℝ) * (2 * π * (1 / 2 : ℝ) ^ (m + 1))
    by_cases hre : (z * c).re < ‖z‖ * Real.cos ((9 / 8 : ℝ) * π * (1 / 2 : ℝ) ^ (m + 1))
    · rw [(angularBump_ev_zero_of_rot_re_lt hre).fderiv_eq, fderiv_const_apply, norm_zero]
      positivity
    · push Not at hre
      have hwne : z * c ≠ 0 :=
        norm_ne_zero_iff.mp ((norm_mul_exp_neg_I z μ).symm ▸ norm_ne_zero_iff.mpr hz_ne)
      have hslit : z * c ∈ slitPlane := mem_slitPlane_iff_arg.mpr ⟨fun harg ↦ by
        have := cos_arg hwne; rw [harg, Real.cos_pi, norm_mul_exp_neg_I] at this
        have := (eq_div_iff (norm_pos_iff.mpr hz_ne).ne').mp this
        nlinarith [cos_nine_eighths_gt_neg_half m, norm_pos_iff.mpr hz_ne], hwne⟩
      let φ : ℂ → ℝ := fun u ↦ arg (u * c)
      have hlog : HasDerivAt (fun u : ℂ ↦ log (u * c)) ((z * c)⁻¹ * (1 * c)) z := by
        simpa [Function.comp_def] using
          (hasDerivAt_log hslit).comp z ((hasDerivAt_id z).mul_const c)
      have hφ_fd : HasFDerivAt φ (imCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ ((z * c)⁻¹ * (1 * c))))) z :=
        (imCLM.hasFDerivAt.comp z (hlog.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ (log_im (u * c)).symm)
      have hφ_bd : ‖fderiv ℝ φ z‖ ≤ 1 / ‖z‖ := by
        rw [hφ_fd.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        have hce : c ≠ 0 := exp_ne_zero _; change |(v • ((z * c)⁻¹ * (1 * c))).im| ≤ 1 / ‖z‖ * ‖v‖
        rw [smul_eq_mul, one_mul, show (z * c)⁻¹ * c = z⁻¹ by field_simp [hz_ne, hce]]
        exact (abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_inv, one_div, mul_comm])
      have hδp : 0 < 2 * δ := by dsimp only [δ]; positivity
      have hfd_s : ∀ s : ℝ, |s| = 1 →
          DifferentiableAt ℝ (fun u ↦ smoothTransition ((s * φ u + (h + δ)) / (2 * δ))) z ∧
          ‖fderiv ℝ (fun u ↦ smoothTransition ((s * φ u + (h + δ)) / (2 * δ))) z‖ ≤
            stB / (2 * δ * ‖z‖) := fun s hs ↦ by
        refine ⟨((Real.smoothTransition.contDiff (n := 2)).differentiable (by simp) _).comp z (by
          simpa [div_eq_mul_inv] using
            ((hφ_fd.differentiableAt.const_mul s).add (differentiableAt_const _)).mul_const
              (2 * δ)⁻¹), ?_⟩
        have h1 := norm_fderiv_st_affine_le hφ_fd.differentiableAt s (h + δ) (2 * δ)
        rw [abs_div, hs, abs_of_pos hδp] at h1
        exact (h1.trans (mul_le_mul_of_nonneg_left hφ_bd (by positivity))).trans_eq
          (by field_simp [hδp.ne', (norm_pos_iff.mpr hz_ne).ne'])
      let f₁ : ℂ → ℝ := fun u ↦ smoothTransition ((1 * φ u + (h + δ)) / (2 * δ))
      let f₂ : ℂ → ℝ := fun u ↦ smoothTransition ((-1 * φ u + (h + δ)) / (2 * δ))
      have hs1 := hfd_s 1 (by norm_num); have hs2 := hfd_s (-1) (by norm_num)
      rw [show angularBump (m + 1) k = fun u ↦ f₁ u * f₂ u by
        ext u; rw [angularBump_def]; simp only [Nat.succ_ne_zero, ↓reduceIte]
        dsimp only [f₁, f₂, φ, c, μ, h, δ]; congr 3 <;> ring, fderiv_fun_mul hs1.1 hs2.1]
      have htri := norm_add_le (f₁ z • fderiv ℝ f₂ z) (f₂ z • fderiv ℝ f₁ z)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (st_nn _),
        abs_of_nonneg (st_nn _)] at htri
      have hprod : ‖f₁ z • fderiv ℝ f₂ z + f₂ z • fderiv ℝ f₁ z‖ ≤ stB / (δ * ‖z‖) := by
        have hsum : stB / (2 * δ * ‖z‖) + stB / (2 * δ * ‖z‖) = stB / (δ * ‖z‖) := by
          field_simp [hδp.ne', (norm_pos_iff.mpr hz_ne).ne']; ring
        linarith [mul_le_mul (st_le1 ((1 * φ z + (h + δ)) / (2 * δ))) hs2.2
            (norm_nonneg _) zero_le_one,
          mul_le_mul (st_le1 ((-1 * φ z + (h + δ)) / (2 * δ))) hs1.2
            (norm_nonneg _) zero_le_one]
      have hden : (3 / 32 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ δ * ‖z‖ := by
        have : (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ δ := by
          dsimp only [δ]; nlinarith [Real.pi_gt_three, hp_pos (m + 1)]
        nlinarith
      refine hprod.trans ((div_le_iff₀ (by positivity)).mpr ?_)
      have h2 : (3 / 32 : ℝ) * ((1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) ≤
          (2 : ℝ) ^ (m + 1) * (δ * ‖z‖) := by
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (m + 1) by positivity]
      rw [hp_mul_two] at h2; nlinarith
/-- Explicit positive gradient/Carleson constant for `Complex.cellBump`. -/
noncomputable def cellBumpGradConst : ℝ := 13464 * π * smoothTransitionDerivBound
/-- Definitional unfolding of `Complex.cellBumpGradConst`. -/
theorem cellBumpGradConst_def : cellBumpGradConst = 13464 * π * smoothTransitionDerivBound := rfl
/-- Positivity of `Complex.cellBumpGradConst`. -/
theorem cellBumpGradConst_pos : 0 < cellBumpGradConst := by
  rw [cellBumpGradConst_def]; have := smoothTransitionDerivBound_pos; positivity
private lemma norm_cw_cellBump_le (n k : ℕ) (z : ℂ) :
    ‖cw (cellBump n k) z‖ ≤ 374 * stB * (2 : ℝ) ^ n := by
  have hM := smoothTransitionDerivBound_pos; by_cases hmem : z ∈ tsupport (cellBump n k)
  · have hcw : ‖cw (cellBump n k) z‖ ≤ ‖fderiv ℝ (cellBump n k) z‖ := by
      have h1 := TauCeti.norm_conjWirtingerDeriv_apply_le (fun w ↦ (cellBump n k w : ℂ)) z 1
      rw [norm_one, mul_one] at h1; exact h1.trans (TauCeti.norm_fderiv_ofReal_comp_le _ z)
    refine hcw.trans ?_; rcases n with _ | m
    · rw [show cellBump 0 k = fun w ↦ radialBump 0 ‖w‖ by
        ext w; simp [cellBump_def, angularBump_def]]
      linarith [norm_fderiv_radialBump_norm_le 0 z]
    · have hz_ge : 1 / 4 ≤ ‖z‖ := by
        linarith [norm_ge_of_mem_tsupport_cellBump (by omega : 1 ≤ m + 1) hmem, hp_succ_le m]
      change ‖fderiv ℝ (fun w ↦ radialBump (m + 1) ‖w‖ * angularBump (m + 1) k w) z‖ ≤ _
      rw [fderiv_fun_mul ((contDiff_radialBump_norm (m + 1)).differentiable (by simp) z)
        ((contDiffAt_angularBump (m + 1) k (norm_ne_zero_iff.mp (by linarith))).differentiableAt
          (by norm_num))]
      have htri := norm_add_le (radialBump (m + 1) ‖z‖ • fderiv ℝ (angularBump (m + 1) k) z)
        (angularBump (m + 1) k z • fderiv ℝ (fun w : ℂ ↦ radialBump (m + 1) ‖w‖) z)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (radialBump_nonneg (m + 1) ‖z‖),
        abs_of_nonneg (angularBump_nonneg (m + 1) k z)] at htri
      linarith [mul_le_mul (radialBump_le_one (m + 1) ‖z‖)
          (norm_fderiv_angularBump_le (m + 1) k hz_ge) (norm_nonneg _) zero_le_one,
        mul_le_mul (angularBump_le_one (m + 1) k z)
          (norm_fderiv_radialBump_norm_le (m + 1) z) (norm_nonneg _) zero_le_one]
  · rw [cw_eq_zero_of_ev_const (notMem_tsupport_iff_eventuallyEq.mp hmem), norm_zero]; positivity
/-- Pointwise weighted $\bar\partial$-bound for `Complex.cellBump`. -/
theorem one_sub_norm_mul_norm_conjWirtingerDeriv_cellBump_le (n k : ℕ) {z : ℂ}
    (_hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖) * ‖conjWirtingerDeriv (fun w ↦ (cellBump n k w : ℂ)) z 1‖ ≤ cellBumpGradConst := by
  have hM := smoothTransitionDerivBound_pos; have hpi := Real.pi_gt_three
  by_cases hmem : z ∈ tsupport (cellBump n k)
  · have h1z : 1 - ‖z‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
      rcases n with _ | m
      · simp only [pow_zero, mul_one]; linarith [norm_nonneg z]
      · linarith [norm_ge_of_mem_tsupport_cellBump (by omega : 1 ≤ m + 1) hmem, hp_pos (m + 1)]
    rw [cellBumpGradConst_def]
    exact ((mul_le_mul h1z (norm_cw_cellBump_le n k z) (norm_nonneg _) (by positivity)).trans_eq
      (by ring : _ = 748 * stB * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n))).trans
      (by rw [hp_mul_two, mul_one]; nlinarith)
  · change (1 - ‖z‖) * ‖cw (cellBump n k) z‖ ≤ _
    rw [cw_eq_zero_of_ev_const (notMem_tsupport_iff_eventuallyEq.mp hmem), norm_zero, mul_zero]
    exact cellBumpGradConst_pos.le
/-- $L^1$ Carleson bound `∫ z in ball 0 1, ‖\bar∂(cellBump n k) z 1‖ ≤ C * 2^{-n}`. -/
theorem integral_norm_conjWirtingerDeriv_cellBump_le (n k : ℕ) :
    ∫ z in ball (0 : ℂ) 1, ‖conjWirtingerDeriv (fun w ↦ (cellBump n k w : ℂ)) z 1‖ ≤
      cellBumpGradConst * (1 / 2 : ℝ) ^ n := by
  have hM := smoothTransitionDerivBound_pos
  have hzo : ∀ {c : ℂ} {R : ℝ}, tsupport (cellBump n k) ⊆ closedBall c R →
      ∀ z ∈ ball (0 : ℂ) 1, z ∉ closedBall c R → cw (cellBump n k) z = 0 :=
    fun hsub _ _ hnot ↦ cw_eq_zero_of_ev_const
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot (hsub h))
  rcases n with _ | m
  · have h1 := setIntegral_cw_le_of_closedBall (contDiff_cellBump 0 k)
      (M := 374 * stB * (2 : ℝ) ^ 0) (R := 1) (by positivity) zero_le_one (c := 0)
      (fun z _ ↦ norm_cw_cellBump_le 0 k z)
      (hzo ((tsupport_cellBump_subset_ball 0 k).trans ball_subset_closedBall))
    rw [cellBumpGradConst_def]; simp only [pow_zero, mul_one, one_pow, one_mul] at h1 ⊢
    nlinarith [Real.pi_pos]
  · set n := m + 1; set p : ℝ := (1 / 2 : ℝ) ^ n; have hp := hp_pos n
    set μ : ℝ := -π + 2 * π * ((k : ℝ) + 1 / 2) * p
    set c₀ : ℂ := ((1 - p : ℝ) : ℂ) * exp ((μ : ℂ) * I)
    have hsub : tsupport (cellBump n k) ⊆ closedBall c₀ (6 * p) := by
      intro z hz; rw [mem_closedBall, dist_eq_norm]
      have hle := norm_le_of_mem_tsupport_cellBump hz
      have hge := norm_ge_of_mem_tsupport_cellBump (by omega : 1 ≤ n) hz
      have hple := hp_succ_le m; have hrot := rot_re_ge_of_mem_tsupport_cellBump hz
      set w := z * exp (-((μ : ℂ) * I))
      rw [show z - c₀ = (w - ((1 - p : ℝ) : ℂ)) * exp ((μ : ℂ) * I) by
        dsimp only [w, c₀]; rw [sub_mul, mul_assoc, ← exp_add]; simp,
        norm_mul, norm_exp_ofReal_mul_I, mul_one]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [Complex.sq_norm, normSq_apply]; simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
      have hns : w.re ^ 2 + w.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← norm_mul_exp_neg_I z μ, Complex.sq_norm, normSq_apply]; ring
      have h1mcos : 1 - Real.cos ((9 / 8 : ℝ) * π * p) ≤ 11 * p ^ 2 := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := (9 / 8 : ℝ) * π * p)
        have h2 := pow_le_pow_left₀ (by positivity)
          (show (9 / 8 : ℝ) * π * p ≤ 9 / 2 * p by nlinarith [Real.pi_lt_four]) 2; nlinarith
      have hre_bd : ‖z‖ - 11 * p ^ 2 ≤ w.re := by
        have h1 : ‖z‖ * (1 - 11 * p ^ 2) ≤ w.re :=
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)).trans hrot
        have hz1 : ‖z‖ ≤ 1 := by linarith [hp_pos (n + 1)]
        nlinarith [sq_nonneg p]
      rw [pow_succ] at hle; nlinarith [sq_nonneg p, norm_nonneg z]
    have h1 := setIntegral_cw_le_of_closedBall (contDiff_cellBump n k)
      (M := 374 * stB * (2 : ℝ) ^ n) (R := 6 * p) (by positivity) (by positivity) (c := c₀)
      (fun z _ ↦ norm_cw_cellBump_le n k z) (hzo hsub)
    rw [cellBumpGradConst_def]
    exact h1.trans_eq (by linear_combination (13464 * π * stB * p) * hp_mul_two n)
/-- Smooth contour cutoff $\chi_U(z) = \sum_{p \in U} \mathrm{cellBump}_{p_1, p_2}(z)$. -/
noncomputable def contourCutoff (U : Finset (ℕ × ℕ)) (z : ℂ) : ℝ := ∑ p ∈ U, cellBump p.1 p.2 z
/-- Definitional unfolding of `Complex.contourCutoff`. -/
theorem contourCutoff_def (U : Finset (ℕ × ℕ)) (z : ℂ) :
    contourCutoff U z = ∑ p ∈ U, cellBump p.1 p.2 z := rfl
/-- Smoothness (`C^2`) of `Complex.contourCutoff U` on all of `ℂ`. -/
theorem contDiff_contourCutoff (U : Finset (ℕ × ℕ)) : ContDiff ℝ 2 (contourCutoff U) :=
  ContDiff.sum fun p _ ↦ contDiff_cellBump p.1 p.2
/-- The topological support of `Complex.contourCutoff U` lies strictly inside `ball (0 : ℂ) 1`. -/
theorem tsupport_contourCutoff_subset_ball (U : Finset (ℕ × ℕ)) :
    tsupport (contourCutoff U) ⊆ ball (0 : ℂ) 1 := by
  have hsub : Function.support (contourCutoff U) ⊆ ⋃ p ∈ U, tsupport (cellBump p.1 p.2) := by
    intro z hz; by_contra hnot; simp only [mem_iUnion, not_exists] at hnot
    exact hz (by rw [contourCutoff_def]; exact Finset.sum_eq_zero fun p hp ↦
      (notMem_tsupport_iff_eventuallyEq.mp (hnot p hp)).self_of_nhds)
  refine (closure_minimal hsub
    (U.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_tsupport _)).trans fun z hz ↦ ?_
  obtain ⟨p, _, hpz⟩ := mem_iUnion₂.mp hz; exact tsupport_cellBump_subset_ball p.1 p.2 hpz
/-- Compact support of `Complex.contourCutoff U`. -/
theorem hasCompactSupport_contourCutoff (U : Finset (ℕ × ℕ)) :
    HasCompactSupport (contourCutoff U) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
    ((subset_tsupport _).trans
      ((tsupport_contourCutoff_subset_ball U).trans ball_subset_closedBall))
/-- Nonnegativity of `Complex.contourCutoff`. -/
theorem contourCutoff_nonneg (U : Finset (ℕ × ℕ)) (z : ℂ) : 0 ≤ contourCutoff U z :=
  Finset.sum_nonneg fun p _ ↦ cellBump_nonneg p.1 p.2 z
private def dyadicCellsUpTo (N : ℕ) : Finset (ℕ × ℕ) := (Finset.range (N + 1)).biUnion fun n ↦
  (Finset.range (2 ^ n)).map ⟨fun k ↦ (n, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩
private lemma mem_dyadicCellsUpTo {N : ℕ} {p : ℕ × ℕ} :
    p ∈ dyadicCellsUpTo N ↔ p.1 ≤ N ∧ p.2 < 2 ^ p.1 := by
  simp only [dyadicCellsUpTo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
  exact ⟨fun ⟨_, hn, _, hk, h⟩ ↦ h ▸ ⟨Nat.lt_succ_iff.mp hn, hk⟩,
    fun ⟨h1, h2⟩ ↦ ⟨p.1, Nat.lt_succ_iff.mpr h1, p.2, h2, rfl⟩⟩
private lemma sum_cellBump_dyadicCellsUpTo (N : ℕ) (z : ℂ) :
    ∑ p ∈ dyadicCellsUpTo N, cellBump p.1 p.2 z = 1 - radialStep (N + 1) ‖z‖ := by
  rw [dyadicCellsUpTo, Finset.sum_biUnion]
  · have hterm : ∀ n ∈ Finset.range (N + 1),
        ∑ p ∈ (Finset.range (2 ^ n)).map ⟨fun k ↦ (n, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩,
          cellBump p.1 p.2 z = radialBump n ‖z‖ := fun n _ ↦ by
      rw [Finset.sum_map]; change ∑ k ∈ Finset.range (2 ^ n), cellBump n k z = radialBump n ‖z‖
      simp only [cellBump_def, ← Finset.mul_sum]; by_cases hz : z = 0
      · subst hz; rcases n with _ | m; · simp [angularBump_def]
        · rw [norm_zero, radialBump_eq_zero_of_le (by omega : 1 ≤ m + 1)
            (by linarith [hp_succ_le m]), zero_mul]
      · rw [sum_angularBump_eq_one n hz, mul_one]
    rw [Finset.sum_congr rfl hterm, sum_radialBump_range]
  · intro a _ b _ hab; refine Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_
    simp only [Finset.mem_map] at hpa hpb; obtain ⟨_, _, rfl⟩ := hpa; obtain ⟨_, _, h2⟩ := hpb
    exact hab (Prod.mk.inj h2).1.symm
/-- Upper bound `contourCutoff U z ≤ 1` for any valid cell finset `U`. -/
theorem contourCutoff_le_one {U : Finset (ℕ × ℕ)} (hU : ∀ p ∈ U, p.2 < 2 ^ p.1) (z : ℂ) :
    contourCutoff U z ≤ 1 := by
  let M : ℕ := U.sup Prod.fst
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_dyadicCellsUpTo.mpr
    ⟨Finset.le_sup (f := Prod.fst) hp, hU p hp⟩ : U ⊆ dyadicCellsUpTo M)
    fun p _ _ ↦ cellBump_nonneg p.1 p.2 z).trans_eq (sum_cellBump_dyadicCellsUpTo M z)
  rw [contourCutoff_def]; linarith [rs_nn (M + 1) ‖z‖]
private lemma contourCutoff_ev_const {N : ℕ} {U B : Finset (ℕ × ℕ)}
    (hU : ∀ p ∈ U, p.1 ≤ N ∧ p.2 < 2 ^ p.1) (hB_rim : ∀ p ∈ U, p.1 = N → p ∈ B)
    (hB_adj : ∀ p q : ℕ × ℕ, p.1 ≤ N → p.2 < 2 ^ p.1 → q.1 ≤ N → q.2 < 2 ^ q.1 →
      dyadicCellAdj p q → p ∈ U → q ∉ U → p ∈ B ∧ q ∈ B)
    {z : ℂ} (hzB : ∀ p ∈ B, z ∉ tsupport (cellBump p.1 p.2)) :
    (contourCutoff U =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ)) ∨
      ((contourCutoff U =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ)) ∧
        ∀ q ∈ dyadicCellsUpTo N, q ∉ U → z ∉ tsupport (cellBump q.1 q.2)) := by
  classical
  by_cases hUhit : ∃ p₀ ∈ U, z ∈ tsupport (cellBump p₀.1 p₀.2)
  · right; obtain ⟨p₀, hp₀U, hp₀z⟩ := hUhit
    have hp₀_notB : p₀ ∉ B := fun h ↦ hzB p₀ h hp₀z
    have hp₀_ltN : p₀.1 < N := lt_of_le_of_ne (hU p₀ hp₀U).1 fun h ↦ hp₀_notB (hB_rim p₀ hp₀U h)
    have hnorm_lt : ‖z‖ < 1 - (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ (N + 1) := by
      have hp : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ (p₀.1 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_succ (1 / 2 : ℝ) N]; linarith [norm_le_of_mem_tsupport_cellBump hp₀z, hp_pos N]
    have hq_not : ∀ q ∈ dyadicCellsUpTo N, q ∉ U → z ∉ tsupport (cellBump q.1 q.2) := by
      intro q hq hqU hqz; rw [mem_dyadicCellsUpTo] at hq
      exact hp₀_notB (hB_adj p₀ q (hU p₀ hp₀U).1 (hU p₀ hp₀U).2 hq.1 hq.2
        (dyadicCellAdj_of_mem_tsupport_cellBump_inter (hU p₀ hp₀U).2 hq.2 hp₀z hqz) hp₀U hqU).1
    refine ⟨?_, hq_not⟩
    have hUsub : U ⊆ dyadicCellsUpTo N := fun p hp ↦ mem_dyadicCellsUpTo.mpr (hU p hp)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hnorm_lt),
      (Filter.eventually_all_finset (dyadicCellsUpTo N \ U)).mpr fun q hq ↦
        notMem_tsupport_iff_eventuallyEq.mp
          (hq_not q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2)] with w hw hsdiff
    have hsum : ∑ p ∈ dyadicCellsUpTo N, cellBump p.1 p.2 w = 1 := by
      rw [sum_cellBump_dyadicCellsUpTo, radialStep_eq_zero_of_le (N + 1)
        (mem_ball_zero_iff.mp hw).le, sub_zero]
    rw [contourCutoff_def]
    linarith [Finset.sum_sdiff hUsub (f := fun p : ℕ × ℕ ↦ cellBump p.1 p.2 w),
      Finset.sum_eq_zero hsdiff]
  · left; push Not at hUhit
    filter_upwards [(Filter.eventually_all_finset U).mpr fun p hp ↦
      notMem_tsupport_iff_eventuallyEq.mp (hUhit p hp)] with w hw
    rw [contourCutoff_def]; exact Finset.sum_eq_zero hw
/-- Off the boundary layer `B`, `\bar∂(contourCutoff U) = 0`. -/
theorem conjWirtingerDeriv_contourCutoff_eq_zero {N : ℕ} {U B : Finset (ℕ × ℕ)}
    (hU : ∀ p ∈ U, p.1 ≤ N ∧ p.2 < 2 ^ p.1) (hB_rim : ∀ p ∈ U, p.1 = N → p ∈ B)
    (hB_adj : ∀ p q : ℕ × ℕ, p.1 ≤ N → p.2 < 2 ^ p.1 → q.1 ≤ N → q.2 < 2 ^ q.1 →
      dyadicCellAdj p q → p ∈ U → q ∉ U → p ∈ B ∧ q ∈ B)
    {z : ℂ} (hzB : ∀ p ∈ B, z ∉ tsupport (cellBump p.1 p.2)) :
    conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1 = 0 :=
  (contourCutoff_ev_const hU hB_rim hB_adj hzB).elim cw_eq_zero_of_ev_const
    fun h ↦ cw_eq_zero_of_ev_const h.1
/-- On `dyadicCellTop n k` with `(n, k) ∈ U` and off `B`, `contourCutoff U z = 1`. -/
theorem contourCutoff_eq_one_of_mem_dyadicCellTop {N : ℕ} {U B : Finset (ℕ × ℕ)}
    (hU : ∀ p ∈ U, p.1 ≤ N ∧ p.2 < 2 ^ p.1) (hB_rim : ∀ p ∈ U, p.1 = N → p ∈ B)
    (hB_adj : ∀ p q : ℕ × ℕ, p.1 ≤ N → p.2 < 2 ^ p.1 → q.1 ≤ N → q.2 < 2 ^ q.1 →
      dyadicCellAdj p q → p ∈ U → q ∉ U → p ∈ B ∧ q ∈ B)
    {n k : ℕ} {z : ℂ} (hz : z ∈ dyadicCellTop n k) (hnk : (n, k) ∈ U)
    (hzB : ∀ p ∈ B, z ∉ tsupport (cellBump p.1 p.2)) : contourCutoff U z = 1 :=
  (contourCutoff_ev_const hU hB_rim hB_adj hzB).elim (fun h0 ↦ by
    have hle : cellBump n k z ≤ contourCutoff U z :=
      Finset.single_le_sum (fun p _ ↦ cellBump_nonneg p.1 p.2 z) hnk
    linarith [cellBump_pos_of_mem_dyadicCellTop hz, h0.self_of_nhds]) fun h ↦ h.1.self_of_nhds
/-- On `dyadicCellTop n k` (`n < N`) with `(n, k) ∉ U` and off `B`, `contourCutoff U z = 0`. -/
theorem contourCutoff_eq_zero_of_mem_dyadicCellTop {N : ℕ} {U B : Finset (ℕ × ℕ)}
    (hU : ∀ p ∈ U, p.1 ≤ N ∧ p.2 < 2 ^ p.1) (hB_rim : ∀ p ∈ U, p.1 = N → p ∈ B)
    (hB_adj : ∀ p q : ℕ × ℕ, p.1 ≤ N → p.2 < 2 ^ p.1 → q.1 ≤ N → q.2 < 2 ^ q.1 →
      dyadicCellAdj p q → p ∈ U → q ∉ U → p ∈ B ∧ q ∈ B)
    {n k : ℕ} (hn : n < N) {z : ℂ} (hz : z ∈ dyadicCellTop n k) (hnk : (n, k) ∉ U)
    (hzB : ∀ p ∈ B, z ∉ tsupport (cellBump p.1 p.2)) : contourCutoff U z = 0 :=
  (contourCutoff_ev_const hU hB_rim hB_adj hzB).elim (fun h0 ↦ h0.self_of_nhds) fun h ↦
    (h.2 (n, k) (mem_dyadicCellsUpTo.mpr ⟨hn.le, hz.2.2 ▸ (dyadicAngIdx_bounds n z).1⟩) hnk
      (subset_tsupport _ (cellBump_pos_of_mem_dyadicCellTop hz).ne')).elim
/-- Smooth radial Möbius cutoff: `0` on `D_ph(b, r/2)` and `1` off `D_ph(b, r)`. -/
noncomputable def zeroDiscCutoff (b : ℂ) (r : ℝ) (z : ℂ) : ℝ := if ‖z‖ < 1 then
  smoothTransition ((normSq (z - b) / normSq (1 - conj b * z) - (r / 2) ^ 2) / (3 / 4 * r ^ 2))
  else 1
/-- Definitional unfolding of `Complex.zeroDiscCutoff`. -/
theorem zeroDiscCutoff_def (b : ℂ) (r : ℝ) (z : ℂ) : zeroDiscCutoff b r z = if ‖z‖ < 1 then
    smoothTransition ((normSq (z - b) / normSq (1 - conj b * z) - (r / 2) ^ 2) / (3 / 4 * r ^ 2))
    else 1 := rfl
private lemma normSq_div_eq_ph_sq (b z : ℂ) :
    normSq (z - b) / normSq (1 - conj b * z) = pseudoHyperbolicExpr z b ^ 2 := by
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow]
/-- Nonnegativity of `Complex.zeroDiscCutoff`. -/
theorem zeroDiscCutoff_nonneg (b : ℂ) (r : ℝ) (z : ℂ) : 0 ≤ zeroDiscCutoff b r z := by
  rw [zeroDiscCutoff_def]; split_ifs; exacts [st_nn _, zero_le_one]
/-- Upper bound `zeroDiscCutoff b r z ≤ 1`. -/
theorem zeroDiscCutoff_le_one (b : ℂ) (r : ℝ) (z : ℂ) : zeroDiscCutoff b r z ≤ 1 := by
  rw [zeroDiscCutoff_def]; split_ifs; exacts [st_le1 _, le_rfl]
/-- Vanishing of `zeroDiscCutoff b r z` on `D_ph(b, r / 2)`. -/
theorem zeroDiscCutoff_eq_zero_of_pseudoHyperbolicExpr_le {b : ℂ} {r : ℝ} (hr0 : 0 < r)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hph : pseudoHyperbolicExpr z b ≤ r / 2) :
    zeroDiscCutoff b r z = 0 := by
  have hzlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [zeroDiscCutoff_def]; simp only [hzlt, ↓reduceIte, normSq_div_eq_ph_sq]
  exact st0 (div_nonpos_of_nonpos_of_nonneg
    (by linarith [pow_le_pow_left₀ (TauCeti.pseudoHyperbolicExpr_nonneg z b) hph 2])
    (by positivity))
/-- `zeroDiscCutoff b r z = 1` outside `ball 0 1` or when `r ≤ ρ(z, b)`. -/
theorem zeroDiscCutoff_eq_one_of_notMem_or_le {b : ℂ} {r : ℝ} (hr0 : 0 < r) {z : ℂ}
    (h : z ∉ ball (0 : ℂ) 1 ∨ r ≤ pseudoHyperbolicExpr z b) : zeroDiscCutoff b r z = 1 := by
  rw [zeroDiscCutoff_def]; rcases h with hout | hge
  · have hnot : ¬‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hout
    simp only [hnot, ↓reduceIte]
  · split_ifs
    · rw [normSq_div_eq_ph_sq]
      exact st1 ((one_le_div (by positivity)).mpr (by linarith [pow_le_pow_left₀ hr0.le hge 2]))
    · rfl
private lemma one_sub_norm_ge_and_dist_le_of_ph_le {b z : ℂ} {r : ℝ}
    (hb : b ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) (hr0 : 0 < r) (hr1 : r ≤ 1 / 4)
    (hph : pseudoHyperbolicExpr z b ≤ r) :
    (3 / 10 : ℝ) * (1 - ‖b‖) ≤ 1 - ‖z‖ ∧ ‖z - b‖ ≤ 4 * r * (1 - ‖b‖) := by
  have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb; have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hbd := norm_and_dist_bounds_of_pseudoHyperbolicExpr_le hb_lt hz_lt hr0.le (by linarith)
    (by rwa [TauCeti.pseudoHyperbolicExpr_comm])
  have hlow : (3 / 10 : ℝ) * (1 - ‖b‖) ≤ 1 - ‖z‖ := by
    have : (3 / 10 : ℝ) ≤ (1 - r) / (2 * (1 + r)) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    nlinarith [sub_pos.mpr hb_lt, hbd.1]
  have hden : ‖1 - conj b * z‖ ≤ 4 * (1 - ‖b‖) := by
    have hconj : ‖1 - conj b * z‖ = ‖1 - conj z * b‖ := by
      rw [← norm_conj (1 - conj z * b)]; simp [mul_comm]
    have : 2 / (1 - r) ^ 2 ≤ 4 := (div_le_iff₀ (by nlinarith)).mpr (by nlinarith)
    rw [hconj]; nlinarith [sub_pos.mpr hb_lt, hbd.2.2.1]
  have hpos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz_lt.le hb_lt
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_le_iff₀ hpos] at hph
  exact ⟨hlow, by nlinarith [norm_nonneg (1 - conj b * z)]⟩
private lemma zeroDiscCutoff_ev_one_of_notMem {b z : ℂ} (hb : b ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) (hz : z ∉ ball (0 : ℂ) 1) :
    zeroDiscCutoff b r =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
  have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hR₀ : 1 - (1 / 10 : ℝ) * (1 - ‖b‖) < ‖z‖ := by
    have : 1 ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
    linarith [sub_pos.mpr hb_lt]
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hR₀] with w hw
  by_cases hw1 : w ∈ ball (0 : ℂ) 1
  · refine zeroDiscCutoff_eq_one_of_notMem_or_le hr0 (Or.inr ?_)
    by_contra hlt; push Not at hlt
    linarith [(one_sub_norm_ge_and_dist_le_of_ph_le hb hw1 hr0 hr1 hlt.le).1, sub_pos.mpr hb_lt]
  · exact zeroDiscCutoff_eq_one_of_notMem_or_le hr0 (Or.inl hw1)
/-- Smoothness (`C^2`) of `Complex.zeroDiscCutoff b r` on all of `ℂ`. -/
theorem contDiff_zeroDiscCutoff {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) : ContDiff ℝ 2 (zeroDiscCutoff b r) := by
  rw [contDiff_iff_contDiffAt]; intro z; by_cases hz : z ∈ ball (0 : ℂ) 1
  · have hmob : ContDiffAt ℂ 2 (discMobius b) z := (contDiffAt_const.sub contDiffAt_id).div
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
      (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hb)
    refine (Real.smoothTransition.contDiffAt.comp z
      ((((hmob.restrict_scalars ℝ).norm_sq ℝ).sub contDiffAt_const).div_const _
        : ContDiffAt ℝ 2 (fun w : ℂ ↦ (‖discMobius b w‖ ^ 2 - (r / 2) ^ 2) / (3 / 4 * r ^ 2)) z)
      ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hwlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    simp only [zeroDiscCutoff_def, hwlt, ↓reduceIte, normSq_div_eq_ph_sq, norm_discMobius,
      TauCeti.pseudoHyperbolicExpr_comm, Function.comp_apply]
  · exact contDiffAt_const.congr_of_eventuallyEq (zeroDiscCutoff_ev_one_of_notMem hb hr0 hr1 hz)
/-- `tsupport (\bar∂(zeroDiscCutoff b r))` lies in `{z ∈ ball 0 1 | r / 2 ≤ ρ(z, b) ≤ r}`. -/
theorem tsupport_conjWirtingerDeriv_zeroDiscCutoff_subset {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    tsupport (fun z ↦ conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r w : ℂ)) z 1) ⊆
      {z ∈ ball (0 : ℂ) 1 | r / 2 ≤ pseudoHyperbolicExpr z b ∧ pseudoHyperbolicExpr z b ≤ r} := by
  have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb; set A : Set ℂ :=
    {z ∈ ball (0 : ℂ) 1 | r / 2 ≤ pseudoHyperbolicExpr z b ∧ pseudoHyperbolicExpr z b ≤ r}
  have hA_closed : IsClosed A := by
    set R₁ : ℝ := 1 - (3 / 10 : ℝ) * (1 - ‖b‖)
    have hR₁ : R₁ < 1 := by dsimp only [R₁]; linarith [sub_pos.mpr hb_lt]
    rw [show A = closedBall (0 : ℂ) R₁ ∩
        (fun z : ℂ ↦ ‖z - b‖ / ‖1 - conj b * z‖) ⁻¹' Icc (r / 2) r by
      ext z; simp only [A, mem_inter_iff, mem_closedBall_zero_iff, mem_preimage, mem_Icc,
        mem_ofPred_eq, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
      refine ⟨fun ⟨hz, hlo, hhi⟩ ↦ ⟨?_, hlo, hhi⟩,
        fun ⟨hz, hlo, hhi⟩ ↦ ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt hz hR₁), hlo, hhi⟩⟩
      have hge := (one_sub_norm_ge_and_dist_le_of_ph_le hb hz hr0 hr1
        (by rwa [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm])).1; dsimp only [R₁]; linarith]
    exact ((continuous_id.sub continuous_const).norm.continuousOn.div
      (continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousOn fun z hz ↦
        (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          ((mem_closedBall_zero_iff.mp hz).trans hR₁.le) hb_lt).ne'
      ).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Icc
  refine closure_minimal (fun z hz ↦ ?_) hA_closed; by_contra hnot; apply hz
  by_cases hz1 : z ∈ ball (0 : ℂ) 1
  · have hcont : ContinuousAt (fun w ↦ pseudoHyperbolicExpr w b) z := by
      simp_rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
      exact ((continuous_id.sub continuous_const).norm.continuousAt).div
        ((continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousAt)
        (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hz1).le hb_lt).ne'
    simp only [A, mem_ofPred_eq, hz1, true_and, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · exact cw_eq_zero_of_ev_const <| by
        filter_upwards [isOpen_ball.mem_nhds hz1, hcont.eventually (gt_mem_nhds hlt)] with w h1 h2
        exact zeroDiscCutoff_eq_zero_of_pseudoHyperbolicExpr_le hr0 h1 h2.le
    · exact cw_eq_zero_of_ev_const <| by
        filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with w h2
        exact zeroDiscCutoff_eq_one_of_notMem_or_le hr0 (Or.inr h2.le)
  · exact cw_eq_zero_of_ev_const (zeroDiscCutoff_ev_one_of_notMem hb hr0 hr1 hz1)
/-- Explicit positive gradient/Carleson constant for `Complex.zeroDiscCutoff`. -/
noncomputable def zeroDiscGradConst : ℝ := 60 * π * smoothTransitionDerivBound
/-- Definitional unfolding of `Complex.zeroDiscGradConst`. -/
theorem zeroDiscGradConst_def : zeroDiscGradConst = 60 * π * smoothTransitionDerivBound := rfl
/-- Positivity of `Complex.zeroDiscGradConst`. -/
theorem zeroDiscGradConst_pos : 0 < zeroDiscGradConst := by
  rw [zeroDiscGradConst_def]; have := smoothTransitionDerivBound_pos; positivity
private lemma norm_cw_zeroDiscCutoff_le {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖cw (zeroDiscCutoff b r) z‖ ≤ (8 / 3 : ℝ) * stB / (r * (1 - ‖z‖)) := by
  have hM := smoothTransitionDerivBound_pos; have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  by_cases hmem : z ∈ tsupport (cw (zeroDiscCutoff b r))
  · have hph := (tsupport_conjWirtingerDeriv_zeroDiscCutoff_subset hb hr0 hr1 hmem).2.2
    let g : ℝ → ℝ := fun s ↦ smoothTransition ((s - (r / 2) ^ 2) / (3 / 4 * r ^ 2))
    have hg_d : HasDerivAt g (deriv smoothTransition
        ((‖discMobius b z‖ ^ 2 - (r / 2) ^ 2) / (3 / 4 * r ^ 2)) * (1 / (3 / 4 * r ^ 2)))
        (‖discMobius b z‖ ^ 2) :=
      (((Real.smoothTransition.contDiff (n := 2)).differentiable (by simp) _).hasDerivAt).comp
        (‖discMobius b z‖ ^ 2) (((hasDerivAt_id _).sub_const _).div_const _)
    have hmob_d : HasDerivAt (discMobius b)
        (((-(1 : ℂ)) * (1 - conj b * z) - (b - z) * (-conj b)) / (1 - conj b * z) ^ 2) z :=
      (by simpa using (hasDerivAt_const z b).fun_sub (hasDerivAt_id z) :
        HasDerivAt (fun w : ℂ ↦ b - w) (-1) z).fun_div
      (by simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul (conj b)) :
        HasDerivAt (fun w : ℂ ↦ 1 - conj b * w) (-conj b) z)
      (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hb)
    have hu := TauCeti.hasFDerivAt_ofReal_comp_norm_sq hg_d
    have hmob_fd := hmob_d.hasFDerivAt.restrictScalars ℝ; have hcomp := hu.comp z hmob_fd
    have hbd1 : ‖cw (zeroDiscCutoff b r) z‖ ≤
        ‖fderiv ℝ (fun u : ℂ ↦ (g (‖u‖ ^ 2) : ℂ)) (discMobius b z)‖ *
          ‖fderiv ℝ (discMobius b) z‖ := by
      have hev : (fun w ↦ (zeroDiscCutoff b r w : ℂ)) =ᶠ[𝓝 z]
          fun w ↦ (g (‖discMobius b w‖ ^ 2) : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        have hwlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        simp only [zeroDiscCutoff_def, hwlt, ↓reduceIte, normSq_div_eq_ph_sq, norm_discMobius,
          TauCeti.pseudoHyperbolicExpr_comm, g]
      rw [cw, hev.conjWirtingerDeriv_eq]; have h1 := TauCeti.norm_conjWirtingerDeriv_apply_le
        (fun w ↦ (g (‖discMobius b w‖ ^ 2) : ℂ)) z 1; rw [norm_one, mul_one] at h1
      exact h1.trans (by
        change ‖fderiv ℝ ((fun u : ℂ ↦ (g (‖u‖ ^ 2) : ℂ)) ∘ discMobius b) z‖ ≤ _
        rw [hcomp.fderiv, ← hu.fderiv, ← hmob_fd.fderiv]
        exact ContinuousLinearMap.opNorm_comp_le _ _)
    have hrad_bd : ‖fderiv ℝ (fun u : ℂ ↦ (g (‖u‖ ^ 2) : ℂ)) (discMobius b z)‖ ≤
        (8 / 3 : ℝ) * stB / r := by
      have h1 := TauCeti.norm_fderiv_ofReal_comp_norm_sq_le hg_d
      have h34 : 0 < 3 / 4 * r ^ 2 := by positivity
      rw [abs_mul, abs_of_pos (one_div_pos.mpr h34), norm_discMobius,
        TauCeti.pseudoHyperbolicExpr_comm] at h1
      have h4 := mul_le_mul (mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_le
        ((pseudoHyperbolicExpr z b ^ 2 - (r / 2) ^ 2) / (3 / 4 * r ^ 2)))
        (one_div_pos.mpr h34).le) hph (TauCeti.pseudoHyperbolicExpr_nonneg _ _) (by positivity)
      exact (by linarith : ‖fderiv ℝ (fun u : ℂ ↦ (g (‖u‖ ^ 2) : ℂ)) (discMobius b z)‖ ≤
        2 * (stB * (1 / (3 / 4 * r ^ 2))) * r).trans_eq (by field_simp [hr0.ne']; ring)
    have hmob_bd : ‖fderiv ℝ (discMobius b) z‖ ≤ 1 / (1 - ‖z‖) := by
      have h1b2 : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
      have hop : ‖fderiv ℝ (discMobius b) z‖ ≤ (1 - ‖b‖ ^ 2) / ‖1 - conj b * z‖ ^ 2 := by
        rw [hmob_fd.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change ‖v • (((-(1 : ℂ)) * (1 - conj b * z) - (b - z) * (-conj b)) /
          (1 - conj b * z) ^ 2)‖ ≤ _
        rw [show (-(1 : ℂ)) * (1 - conj b * z) - (b - z) * (-conj b) =
            -((1 - ‖b‖ ^ 2 : ℝ) : ℂ) by push_cast; rw [← mul_conj']; ring,
          smul_eq_mul, norm_mul, norm_div, norm_neg, Complex.norm_of_nonneg h1b2,
          norm_pow, mul_comm]
      have hle1 : (1 - ‖z‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖1 - conj b * z‖ ^ 2 ≤ 1 := by
        rw [← one_sub_pseudoHyperbolicExpr_sq hz_lt hb_lt]
        linarith [sq_nonneg (pseudoHyperbolicExpr z b)]
      exact hop.trans (((le_div_iff₀ (by nlinarith [norm_nonneg z] : 0 < 1 - ‖z‖ ^ 2)).mpr
        (by linarith [show (1 - ‖b‖ ^ 2) / ‖1 - conj b * z‖ ^ 2 * (1 - ‖z‖ ^ 2) =
          (1 - ‖z‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖1 - conj b * z‖ ^ 2 by ring])).trans
        (one_div_le_one_div_of_le h1z (by nlinarith [norm_nonneg z])))
    exact (hbd1.trans (mul_le_mul hrad_bd hmob_bd (norm_nonneg _) (by positivity))).trans_eq
      (by field_simp [hr0.ne', h1z.ne'])
  · rw [(notMem_tsupport_iff_eventuallyEq.mp hmem).self_of_nhds, Pi.zero_apply, norm_zero]
    positivity
/-- Pointwise weighted $\bar\partial$-bound for `Complex.zeroDiscCutoff`. -/
theorem one_sub_norm_mul_norm_conjWirtingerDeriv_zeroDiscCutoff_le {b : ℂ}
    (hb : b ∈ ball (0 : ℂ) 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖) * ‖conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r w : ℂ)) z 1‖ ≤
      zeroDiscGradConst / r := by
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hM := smoothTransitionDerivBound_pos; have hpi := Real.pi_gt_three
  rw [zeroDiscGradConst_def]
  exact ((mul_le_mul_of_nonneg_left (norm_cw_zeroDiscCutoff_le hb hr0 hr1 hz) h1z.le).trans_eq
    (by field_simp [h1z.ne', hr0.ne'] : _ = (8 / 3 : ℝ) * stB / r)).trans
    (div_le_div_of_nonneg_right (by nlinarith) hr0.le)
/-- $r$-independent $L^1$ Carleson bound for `Complex.zeroDiscCutoff`. -/
theorem integral_norm_conjWirtingerDeriv_zeroDiscCutoff_le {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    ∫ z in ball (0 : ℂ) 1, ‖conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r w : ℂ)) z 1‖ ≤
      zeroDiscGradConst * (1 - ‖b‖) := by
  have hM := smoothTransitionDerivBound_pos
  have h1b : 0 < 1 - ‖b‖ := sub_pos.mpr (mem_ball_zero_iff.mp hb)
  set M : ℝ := (80 / 9 : ℝ) * stB / (r * (1 - ‖b‖)); set R : ℝ := 4 * r * (1 - ‖b‖)
  have h1 := setIntegral_cw_le_of_closedBall (contDiff_zeroDiscCutoff hb hr0 hr1)
    (M := M) (R := R) (by positivity) (by positivity) (c := b) (fun z hz ↦ by
      by_cases hmem : z ∈ tsupport (cw (zeroDiscCutoff b r))
      · have hge := (one_sub_norm_ge_and_dist_le_of_ph_le hb hz hr0 hr1
          (tsupport_conjWirtingerDeriv_zeroDiscCutoff_subset hb hr0 hr1 hmem).2.2).1
        exact ((norm_cw_zeroDiscCutoff_le hb hr0 hr1 hz).trans (div_le_div_of_nonneg_left
          (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hge hr0.le))).trans_eq
          (by dsimp only [M]; field_simp [hr0.ne', h1b.ne']; ring)
      · rw [(notMem_tsupport_iff_eventuallyEq.mp hmem).self_of_nhds, Pi.zero_apply, norm_zero]
        positivity)
    fun z hz hnot ↦ by
      by_contra hne; exact hnot (mem_closedBall.mpr (by
        rw [dist_eq_norm]; exact (one_sub_norm_ge_and_dist_le_of_ph_le hb hz hr0 hr1
          (tsupport_conjWirtingerDeriv_zeroDiscCutoff_subset hb hr0 hr1
            (subset_tsupport _ hne)).2.2).2))
  rw [zeroDiscGradConst_def]
  rw [show M * (R ^ 2 * π) = ((1280 / 9 : ℝ) * r) * (π * stB * (1 - ‖b‖)) by
    dsimp only [M, R]; field_simp [hr0.ne', h1b.ne']; ring] at h1
  linarith [mul_le_mul_of_nonneg_right (show (1280 / 9 : ℝ) * r ≤ 60 by linarith)
    (show 0 ≤ π * stB * (1 - ‖b‖) by positivity)]
/-- **Dyadic-box covering of boundary balls**: `ball 0 1 ∩ ball ζ r` is covered by at most 3
dyadic Carleson boxes at a generation `n₀` with `(1 / 2) ^ n₀ ≤ 8 * r`. -/
theorem exists_three_dyadicCarlesonBox_cover_ball {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr : 0 < r) :
    ∃ n₀ k₁ k₂ k₃ : ℕ, k₁ < 2 ^ n₀ ∧ k₂ < 2 ^ n₀ ∧ k₃ < 2 ^ n₀ ∧ (1 / 2 : ℝ) ^ n₀ ≤ 8 * r ∧
      ball (0 : ℂ) 1 ∩ ball ζ r ⊆
        dyadicCarlesonBox n₀ k₁ ∪ dyadicCarlesonBox n₀ k₂ ∪ dyadicCarlesonBox n₀ k₃ := by
  classical
  by_cases hr_big : 1 / 8 ≤ r
  · refine ⟨0, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num; linarith, ?_⟩
    rintro z ⟨hz, _⟩; left; left; refine mem_dyadicCarlesonBox_iff.mpr ⟨hz, by simp, ?_⟩
    have := (dyadicAngIdx_bounds 0 z).1; simp at this; omega
  · push Not at hr_big
    have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < r := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨n, by rw [pow_succ]; linarith [hp_pos n]⟩
    let n₀ : ℕ := Nat.find hex; have hn₀ : (1 / 2 : ℝ) ^ (n₀ + 1) < r := Nat.find_spec hex
    have hr_le : r ≤ (1 / 2 : ℝ) ^ n₀ := by
      cases hN : n₀ with
      | zero => simp; linarith
      | succ m => exact not_lt.mp (Nat.find_min hex (by omega : m < n₀))
    let N : ℕ := 2 ^ n₀; have hN_pos : 0 < N := by positivity
    let k := dyadicAngIdx n₀ ζ
    refine ⟨n₀, k, (k + 1) % N, (k + N - 1) % N, (dyadicAngIdx_bounds n₀ ζ).1,
      Nat.mod_lt _ hN_pos, Nat.mod_lt _ hN_pos, by rw [pow_succ] at hn₀; linarith, ?_⟩
    rintro z ⟨hz1, hzr⟩; rw [mem_ball, dist_eq_norm] at hzr; have h1z_lt : 1 - ‖z‖ < r := by
      have := norm_sub_norm_le ζ z; rw [hζ, norm_sub_rev] at this; linarith
    have h1z_le : 1 - ‖z‖ ≤ (1 / 2 : ℝ) ^ n₀ := by linarith
    have hcd_lt : circleDist (dyadicAngle z) (dyadicAngle ζ) < (1 / 2 : ℝ) ^ n₀ := by
      let ez := exp (((2 * π * dyadicAngle z - π : ℝ) : ℂ) * I)
      let eζ := exp (((2 * π * dyadicAngle ζ - π : ℝ) : ℂ) * I); have hed : ‖ez - eζ‖ < 2 * r := by
        have hζe : ζ = eζ := by
          have := eq_norm_mul_exp_dyadicAngle ζ; rw [hζ] at this
          simpa only [ofReal_one, one_mul] using this
        have hze : z = (‖z‖ : ℂ) * ez := eq_norm_mul_exp_dyadicAngle z
        have htri : ‖ez - eζ‖ ≤ ‖((1 - ‖z‖ : ℝ) : ℂ) * ez‖ + ‖z - ζ‖ := by
          rw [show ez - eζ = ((1 - ‖z‖ : ℝ) : ℂ) * ez + (z - ζ) by
            push_cast; linear_combination -hze + hζe]; exact norm_add_le _ _
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hz1).le)] at htri
        linarith
      set d := circleDist (dyadicAngle z) (dyadicAngle ζ)
      have hnn := circleDist_nonneg (dyadicAngle_mem_Ico z) (dyadicAngle_mem_Ico ζ)
      have hle := circleDist_le_half (dyadicAngle z) (dyadicAngle ζ)
      have h4d : 4 * d ≤ ‖ez - eζ‖ := by
        rw [norm_exp_two_pi_sub_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le hnn) (by nlinarith [Real.pi_pos]))]
        have h := Real.mul_le_sin (x := π * d) (by positivity) (by nlinarith [Real.pi_pos])
        linarith [show 2 / π * (π * d) = 2 * d by field_simp [Real.pi_ne_zero]]
      linarith
    have hjb := dyadicAngIdx_bounds n₀ z; have hkb := dyadicAngIdx_bounds n₀ ζ
    have hdj := circleDist_angIdx_le n₀ z; rw [circleDist_comm] at hdj
    rcases ang_adj_of_circleDist_lt hjb.1 hkb.1 (by
      linarith [circleDist_triangle (center_mem_Ico hjb.1) (dyadicAngle_mem_Ico z)
        (dyadicAngle_mem_Ico ζ), circleDist_triangle (center_mem_Ico hjb.1) (dyadicAngle_mem_Ico ζ)
        (center_mem_Ico hkb.1), circleDist_angIdx_le n₀ ζ]) with h0 | h1 | h2
    · exact Or.inl (Or.inl (mem_dyadicCarlesonBox_iff.mpr ⟨hz1, h1z_le, h0⟩))
    · exact Or.inr <| mem_dyadicCarlesonBox_iff.mpr
        ⟨hz1, h1z_le, (mod_pred_of_succ_mod_eq hN_pos hjb.1 h1).symm⟩
    · exact Or.inl (Or.inr (mem_dyadicCarlesonBox_iff.mpr ⟨hz1, h1z_le, h2.symm⟩))
end Complex
